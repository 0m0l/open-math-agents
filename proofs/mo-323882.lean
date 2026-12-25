import OMAStatements.S_mo_323882
import Mathlib

namespace OMA.P_mo_323882

open OMA.S_mo_323882

private lemma e8Root_gram (i j : Fin 8) : dot8Q (e8Root i) (e8Root j) = (cartanE8 i j : ℚ) := by
  fin_cases i <;> fin_cases j <;>
    (simp only [dot8Q, e8Root, cartanE8, Fin.sum_univ_eight, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num)

private lemma e8Mat_det : (Matrix.of fun i j : Fin 8 => e8Root i j).det = -1 := by
  let G : Matrix (Fin 8) (Fin 8) ℚ := Matrix.of fun i j => e8Root i j
  let U : Matrix (Fin 8) (Fin 8) ℚ := Matrix.of ![
    ![1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0],
    ![1/2, 1, 3/2, 1, 1/2, 0, -1/2, 1]]
  have hUdet : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular U]
    · simp [U, Fin.prod_univ_eight]
    · intro i j hij
      have hlt : i < j := hij
      fin_cases i <;> fin_cases j <;>
        first | exact absurd hlt (by decide) | simp [U]
  have hUG_tri : (U * G).IsUpperTriangular := by
    intro i j hij
    have hlt : j < i := hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hlt (by decide) |
        (simp [U, G, e8Root, Matrix.mul_apply, Fin.sum_univ_eight]; try norm_num)
  have hUGdet : (U * G).det = -1 := by
    rw [Matrix.det_of_isUpperTriangular hUG_tri]
    simp only [U, G, e8Root, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_eight,
      Fin.prod_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hmul : U.det * G.det = -1 := by rw [← Matrix.det_mul, hUGdet]
  rw [hUdet, one_mul] at hmul
  exact hmul

private lemma cartanE8_posdef (v : Fin 8 → ℝ) (hv : v ≠ 0) :
    0 < ∑ i : Fin 8, ∑ j : Fin 8, v i * (cartanE8 i j : ℝ) * v j := by
  let G : Matrix (Fin 8) (Fin 8) ℝ := Matrix.of fun i j => (e8Root i j : ℝ)
  have hGG : ∀ i j : Fin 8, ∑ k : Fin 8, G i k * G j k = (cartanE8 i j : ℝ) := by
    intro i j
    have hq := e8Root_gram i j
    have hr := congrArg (fun q : ℚ => (q : ℝ)) hq
    simpa [dot8Q, G] using hr
  have hsq : ∑ i : Fin 8, ∑ j : Fin 8, v i * (cartanE8 i j : ℝ) * v j =
      ∑ k : Fin 8, (∑ i : Fin 8, v i * G i k) ^ 2 := by
    calc ∑ i : Fin 8, ∑ j : Fin 8, v i * (cartanE8 i j : ℝ) * v j
        = ∑ i : Fin 8, ∑ j : Fin 8, ∑ k : Fin 8, (v i * G i k) * (v j * G j k) := by
            apply Finset.sum_congr rfl; intro i _
            apply Finset.sum_congr rfl; intro j _
            rw [← hGG i j, Finset.mul_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro k _; ring
      _ = ∑ k : Fin 8, ∑ i : Fin 8, ∑ j : Fin 8, (v i * G i k) * (v j * G j k) := by
            calc ∑ i : Fin 8, ∑ j : Fin 8, ∑ k : Fin 8, (v i * G i k) * (v j * G j k)
                = ∑ i : Fin 8, ∑ k : Fin 8, ∑ j : Fin 8, (v i * G i k) * (v j * G j k) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ k : Fin 8, ∑ i : Fin 8, ∑ j : Fin 8, (v i * G i k) * (v j * G j k) :=
                  Finset.sum_comm
      _ = ∑ k : Fin 8, (∑ i : Fin 8, v i * G i k) ^ 2 := by
            apply Finset.sum_congr rfl; intro k _
            rw [sq, Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _
            rw [Finset.mul_sum]
  rw [hsq]
  have hnn : 0 ≤ ∑ k : Fin 8, (∑ i : Fin 8, v i * G i k) ^ 2 :=
    Finset.sum_nonneg fun k _ => sq_nonneg _
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · exfalso
    have hzero : ∀ k : Fin 8, ∑ i : Fin 8, v i * G i k = 0 := fun k =>
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun r _ => sq_nonneg _)).mp h0.symm k
        (Finset.mem_univ k))
    have hGt_mul : G.transpose.mulVec v = 0 := by
      funext k
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
      have := hzero k
      convert this using 1; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hGdet : G.det = -1 := by
      have hq := congrArg (fun q : ℚ => (q : ℝ)) e8Mat_det
      have hmap : G = (Rat.castHom ℝ).mapMatrix (Matrix.of fun i j : Fin 8 => e8Root i j) := by
        ext i j; simp [G]
      rw [hmap, ← RingHom.map_det]
      simpa using hq
    have hGtdet : G.transpose.det ≠ 0 := by
      rw [Matrix.det_transpose, hGdet]; norm_num
    exact hGtdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, hGt_mul⟩)
  · exact hpos

private lemma memD8Plus_iff (x : Fin 8 → ℚ) :
    MemD8Plus x ↔ ∃ c : Fin 8 → ℤ, x = ∑ i : Fin 8, (c i : ℚ) • e8Root i := by
  constructor
  · rintro ⟨hpar, t, hsum⟩
    have hsum8 : x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 = 2 * (t : ℚ) := by
      rw [Fin.sum_univ_eight] at hsum; linarith
    rcases hpar with hint | hhalf
    · choose k hk using hint
      let c7 : ℤ := 2 * (t - k 7)
      let c6 : ℤ := t
      let c0 : ℤ := k 0 + (t - k 7)
      let c1 : ℤ := c0 + k 1 + (t - k 7)
      let c2 : ℤ := c1 + k 2 + (t - k 7)
      let c3 : ℤ := c2 + k 3 - (t - k 7)
      let c4 : ℤ := c3 + k 4 - (t - k 7)
      let c5 : ℤ := c4 + k 5 - (t - k 7)
      refine ⟨![c0, c1, c2, c3, c4, c5, c6, c7], ?_⟩
      funext i; fin_cases i <;>
        (simp only [Finset.sum_apply, Fin.sum_univ_eight, Pi.smul_apply, smul_eq_mul,
          e8Root, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          hk, c0, c1, c2, c3, c4, c5, c6, c7]; push_cast; try ring)
      have hks : (k 0 : ℚ) + k 1 + k 2 + k 3 + k 4 + k 5 + k 6 + k 7 = 2 * t := by
        simpa [hk] using hsum8
      linarith
    · choose k hk using hhalf
      let c7 : ℤ := 2 * (t - k 7) - 1
      let c6 : ℤ := t
      let c0 : ℤ := k 0 + (t - k 7)
      let c1 : ℤ := c0 + k 1 + (t - k 7)
      let c2 : ℤ := c1 + k 2 + (t - k 7)
      let c3 : ℤ := c2 + k 3 - (t - k 7) + 1
      let c4 : ℤ := c3 + k 4 - (t - k 7) + 1
      let c5 : ℤ := c4 + k 5 - (t - k 7) + 1
      refine ⟨![c0, c1, c2, c3, c4, c5, c6, c7], ?_⟩
      funext i; fin_cases i <;>
        (simp only [Finset.sum_apply, Fin.sum_univ_eight, Pi.smul_apply, smul_eq_mul,
          e8Root, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          hk, c0, c1, c2, c3, c4, c5, c6, c7]; push_cast; try ring)
      have hks : (k 0 : ℚ) + k 1 + k 2 + k 3 + k 4 + k 5 + k 6 + k 7 + 4 = 2 * t := by
        have := hsum8; simp only [hk] at this; linarith
      linarith
  · rintro ⟨c, rfl⟩
    have hsum : ∑ i : Fin 8, (∑ j : Fin 8, (c j : ℚ) • e8Root j) i = 2 * (c 6 : ℚ) := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_eight, e8Root,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    refine ⟨?_, c 6, hsum⟩
    by_cases hev : Even (c 7)
    · left
      rcases hev with ⟨m, hm⟩
      intro i; fin_cases i
      · exact ⟨c 0 - m, by simp [Fin.sum_univ_eight, e8Root, hm]; push_cast; ring⟩
      · exact ⟨c 1 - c 0 - m, by simp [Fin.sum_univ_eight, e8Root, hm]; push_cast; ring⟩
      · exact ⟨c 2 - c 1 - m, by simp [Fin.sum_univ_eight, e8Root, hm]; push_cast; ring⟩
      · exact ⟨c 3 - c 2 + m, by simp [Fin.sum_univ_eight, e8Root, hm]; push_cast; ring⟩
      · exact ⟨c 4 - c 3 + m, by simp [Fin.sum_univ_eight, e8Root, hm]; push_cast; ring⟩
      · exact ⟨c 5 - c 4 + m, by simp [Fin.sum_univ_eight, e8Root, hm]; push_cast; ring⟩
      · exact ⟨c 6 - c 5 + m, by simp [Fin.sum_univ_eight, e8Root, hm]; push_cast; ring⟩
      · exact ⟨c 6 - m, by simp [Fin.sum_univ_eight, e8Root, hm]; push_cast; ring⟩
    · right
      have hodd : ∃ m : ℤ, c 7 = 2 * m + 1 := Int.not_even_iff_odd.mp hev
      rcases hodd with ⟨m, hm⟩
      intro i; fin_cases i
      · exact ⟨c 0 - m - 1, by simp [Fin.sum_univ_eight, e8Root, hm]; push_cast; ring⟩
      · exact ⟨c 1 - c 0 - m - 1, by simp [Fin.sum_univ_eight, e8Root, hm]; push_cast; ring⟩
      · exact ⟨c 2 - c 1 - m - 1, by simp [Fin.sum_univ_eight, e8Root, hm]; push_cast; ring⟩
      · exact ⟨c 3 - c 2 + m, by simp [Fin.sum_univ_eight, e8Root, hm]; push_cast; ring⟩
      · exact ⟨c 4 - c 3 + m, by simp [Fin.sum_univ_eight, e8Root, hm]; push_cast; ring⟩
      · exact ⟨c 5 - c 4 + m, by simp [Fin.sum_univ_eight, e8Root, hm]; push_cast; ring⟩
      · exact ⟨c 6 - c 5 + m, by simp [Fin.sum_univ_eight, e8Root, hm]; push_cast; ring⟩
      · exact ⟨c 6 - m - 1, by simp [Fin.sum_univ_eight, e8Root, hm]; push_cast; ring⟩

private lemma d8Roots_card : d8Roots.card = 112 := by
  unfold d8Roots
  have hpairs : (Finset.univ.filter fun p : Fin 8 × Fin 8 => p.1 < p.2).card = 28 := by decide
  rw [Finset.card_biUnion]
  · have hfour : ∀ p ∈ Finset.univ.filter (fun p : Fin 8 × Fin 8 => p.1 < p.2),
        ({fun k => if k = p.1 then (1 : ℤ) else if k = p.2 then 1 else 0,
          fun k => if k = p.1 then 1 else if k = p.2 then -1 else 0,
          fun k => if k = p.1 then -1 else if k = p.2 then 1 else 0,
          fun k => if k = p.1 then -1 else if k = p.2 then -1 else 0} : Finset (Fin 8 → ℤ)).card = 4 := by
      intro p hp
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2.ne
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp; intro h; have := congrFun h p.2; simp [hne.symm] at this
      · simp; constructor <;> intro h
        · have := congrFun h p.1; simp at this
        · have := congrFun h p.1; simp at this
      · simp; refine ⟨?_, ?_, ?_⟩ <;> intro h
        · have := congrFun h p.2; simp [hne.symm] at this
        · have := congrFun h p.1; simp at this
        · have := congrFun h p.1; simp at this
    rw [Finset.sum_congr rfl hfour, Finset.sum_const, hpairs]; norm_num
  · intro p hp q hq hpq
    have hplt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hqlt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hvp hvq
    have hsupp : ∀ (a b : Fin 8), a < b →
        v ∈ ({fun k => if k = a then (1 : ℤ) else if k = b then 1 else 0,
              fun k => if k = a then 1 else if k = b then -1 else 0,
              fun k => if k = a then -1 else if k = b then 1 else 0,
              fun k => if k = a then -1 else if k = b then -1 else 0} : Finset (Fin 8 → ℤ)) →
        ∀ k : Fin 8, v k ≠ 0 ↔ k = a ∨ k = b := by
      intro a b hab hv k
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;>
        by_cases h1 : k = a <;> by_cases h2 : k = b <;> simp [h1, h2, hab.ne, hab.ne.symm]
    have h1 := hsupp p.1 p.2 hplt hvp
    have h2 := hsupp q.1 q.2 hqlt hvq
    have hp1 : p.1 = q.1 ∨ p.1 = q.2 := (h2 p.1).mp ((h1 p.1).mpr (Or.inl rfl))
    have hp2 : p.2 = q.1 ∨ p.2 = q.2 := (h2 p.2).mp ((h1 p.2).mpr (Or.inr rfl))
    apply hpq; apply Prod.ext
    · rcases hp1 with h | h <;> rcases hp2 with h' | h'
      · exact absurd (h.trans h'.symm) hplt.ne
      · exact h
      · exact absurd (lt_trans (h ▸ hqlt) (h' ▸ hplt)) (lt_irrefl _)
      · exact absurd (h.trans h'.symm) hplt.ne
    · rcases hp1 with h | h <;> rcases hp2 with h' | h'
      · exact absurd (h.trans h'.symm) hplt.ne
      · exact h'
      · exact absurd (lt_trans (h ▸ hqlt) (h' ▸ hplt)) (lt_irrefl _)
      · exact absurd (h.trans h'.symm) hplt.ne

private lemma spinPlusRoots_card : spinPlusRoots.card = 128 := by
  unfold spinPlusRoots
  rw [Finset.card_image_of_injective]
  · set S := (Finset.univ : Finset (Fin 8 → Bool))
    set E := S.filter fun b => Even ((Finset.univ.filter fun i : Fin 8 => b i = true).card)
    set O := S.filter fun b => ¬ Even ((Finset.univ.filter fun i : Fin 8 => b i = true).card)
    have hsum : E.card + O.card = 256 := by
      have h := Finset.card_filter_add_card_filter_not (s := S)
        (fun b => Even ((Finset.univ.filter fun i : Fin 8 => b i = true).card))
      simpa [S, E, O] using h
    let flip : (Fin 8 → Bool) → (Fin 8 → Bool) := fun b => Function.update b 0 (!b 0)
    have hflip_inv : ∀ b, flip (flip b) = b := fun b => by
      funext i; by_cases hi : i = 0
      · subst hi; simp [flip]
      · simp [flip, hi]
    have hflip_par : ∀ b, Even ((Finset.univ.filter fun i : Fin 8 => flip b i = true).card) ↔
        ¬ Even ((Finset.univ.filter fun i : Fin 8 => b i = true).card) := by
      intro b
      let A := (Finset.univ.erase (0 : Fin 8)).filter fun i : Fin 8 => b i = true
      have hsub : ∀ f : Fin 8 → Bool, (∀ i ≠ 0, f i = b i) →
          (Finset.univ.filter fun i : Fin 8 => f i = true).card =
            A.card + (if f 0 = true then 1 else 0) := by
        intro f hf
        have heq : (Finset.univ.filter fun i : Fin 8 => f i = true) =
            if f 0 = true then insert 0 A else A := by
          ext i; by_cases hi : i = 0
          · subst hi; by_cases h0 : f 0 = true <;> simp [h0, A]
          · by_cases h0 : f 0 = true <;> simp [h0, A, hi, hf i hi]
        rw [heq]; by_cases h0 : f 0 = true
        · rw [if_pos h0, if_pos h0]
          exact Finset.card_insert_of_notMem (by simp [A])
        · rw [if_neg h0, if_neg h0, add_zero]
      rw [hsub (flip b) (fun i hi => by simp [flip, hi]), hsub b (fun _ _ => rfl)]
      simp only [flip, Function.update_self]
      cases h0 : b 0 <;> simp [Nat.even_add_one]
    have heq_card : E.card = O.card :=
      Finset.card_bij (fun b _ => flip b)
        (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hflip_par b).not.mpr (by
          rw [not_not]; exact (Finset.mem_filter.mp hb).2)⟩)
        (fun a _ b _ h => by have := congrArg flip h; simpa [hflip_inv] using this)
        (fun b hb => ⟨flip b, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hflip_par b).mpr (Finset.mem_filter.mp hb).2⟩, hflip_inv b⟩)
    omega
  · intro b₁ b₂ h
    funext i
    have hi := congrFun h i
    by_cases h1 : b₁ i <;> by_cases h2 : b₂ i <;> simp [h1, h2] at hi ⊢ <;> norm_num at hi

end OMA.P_mo_323882

open OMA.P_mo_323882 OMA.S_mo_323882 in
theorem OMA.solution : type_of% @OMA.S_mo_323882.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, cartanE8_posdef⟩, ⟨e8Root_gram, memD8Plus_iff, ?_⟩, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [cartanE8, Matrix.transpose_apply]
  · intro i; fin_cases i <;> simp [cartanE8]
  · intro v
    refine ⟨v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2 + v 5 ^ 2 + v 6 ^ 2 + v 7 ^ 2 -
      v 0 * v 1 - v 1 * v 2 - v 2 * v 3 - v 2 * v 7 - v 3 * v 4 - v 4 * v 5 - v 5 * v 6, ?_⟩
    simp only [Fin.sum_univ_eight, cartanE8, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  · let G : Matrix (Fin 8) (Fin 8) ℚ := Matrix.of fun i j => e8Root i j
    have hGG : G * G.transpose = (Int.castRingHom ℚ).mapMatrix cartanE8 := by
      ext i j
      have := e8Root_gram i j
      simpa [G, dot8Q, Matrix.mul_apply, Matrix.transpose_apply] using this
    have hdetQ : ((cartanE8.det : ℤ) : ℚ) = 1 := by
      have h1 := congrArg Matrix.det hGG
      rw [Matrix.det_mul, Matrix.det_transpose, e8Mat_det] at h1
      rw [← RingHom.map_det] at h1
      simpa using h1.symm
    exact_mod_cast hdetQ
  · intro x hx
    obtain ⟨c, rfl⟩ := (memD8Plus_iff x).mp hx
    have hdot : dot8Q (∑ i : Fin 8, (c i : ℚ) • e8Root i) (∑ i : Fin 8, (c i : ℚ) • e8Root i) =
        ∑ i : Fin 8, ∑ j : Fin 8, (c i : ℚ) * (cartanE8 i j : ℚ) * (c j : ℚ) := by
      unfold dot8Q
      calc ∑ k : Fin 8, (∑ i : Fin 8, (c i : ℚ) * e8Root i k) *
              (∑ j : Fin 8, (c j : ℚ) * e8Root j k)
          = ∑ i : Fin 8, ∑ j : Fin 8, (c i : ℚ) * (dot8Q (e8Root i) (e8Root j)) * (c j : ℚ) := by
              have h1 : ∀ k : Fin 8, (∑ i : Fin 8, (c i : ℚ) * e8Root i k) *
                  (∑ j : Fin 8, (c j : ℚ) * e8Root j k) =
                  ∑ i : Fin 8, ∑ j : Fin 8, (c i : ℚ) * (e8Root i k * e8Root j k) * (c j : ℚ) := by
                intro k; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
              simp_rw [h1]
              rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
              rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
              unfold dot8Q; rw [Finset.mul_sum, Finset.sum_mul]
        _ = ∑ i : Fin 8, ∑ j : Fin 8, (c i : ℚ) * (cartanE8 i j : ℚ) * (c j : ℚ) := by
              apply Finset.sum_congr rfl; intro i _
              apply Finset.sum_congr rfl; intro j _; rw [e8Root_gram i j]
    have hsimp : dot8Q (∑ i : Fin 8, (c i : ℚ) • e8Root i) (∑ i : Fin 8, (c i : ℚ) • e8Root i) =
        2 * (((c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2 + c 4 ^ 2 + c 5 ^ 2 + c 6 ^ 2 + c 7 ^ 2 -
          c 0 * c 1 - c 1 * c 2 - c 2 * c 3 - c 2 * c 7 - c 3 * c 4 - c 4 * c 5 - c 5 * c 6) : ℤ) : ℚ) := by
      rw [hdot]
      simp only [Fin.sum_univ_eight, cartanE8, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      push_cast; ring
    exact ⟨_, hsimp⟩
  · refine ⟨⟨d8Roots_card, fun r hr => ?_⟩, ⟨spinPlusRoots_card, fun r hr => ?_⟩,
      by rw [d8Roots_card, spinPlusRoots_card], by norm_num, by norm_num⟩
    · simp only [d8Roots, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton] at hr
      obtain ⟨⟨a, b⟩, hab, hcase⟩ := hr
      have hs : ∀ s₁ s₂ : ℤ, (s₁ = 1 ∨ s₁ = -1) → (s₂ = 1 ∨ s₂ = -1) →
          MemD8 (fun k => if k = a then s₁ else if k = b then s₂ else 0) ∧
          ∑ i : Fin 8, (if i = a then s₁ else if i = b then s₂ else 0) ^ 2 = 2 := by
        intro s₁ s₂ hs1 hs2
        have hsum : ∑ i : Fin 8, (if i = a then s₁ else if i = b then s₂ else 0) = s₁ + s₂ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.ne.symm, Finset.mem_univ b⟩)]
          have hz : ∑ i ∈ (Finset.univ.erase a).erase b,
              (if i = a then s₁ else if i = b then s₂ else 0) = 0 :=
            Finset.sum_eq_zero fun i hi => by
              have hb : i ≠ b := (Finset.mem_erase.mp hi).1
              have ha : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
              simp [ha, hb]
          rw [hz, add_zero]; simp [hab.ne.symm]
        have hsq : ∑ i : Fin 8, (if i = a then s₁ else if i = b then s₂ else 0) ^ 2 =
            s₁ ^ 2 + s₂ ^ 2 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.ne.symm, Finset.mem_univ b⟩)]
          have hz : ∑ i ∈ (Finset.univ.erase a).erase b,
              (if i = a then s₁ else if i = b then s₂ else 0) ^ 2 = 0 :=
            Finset.sum_eq_zero fun i hi => by
              have hb : i ≠ b := (Finset.mem_erase.mp hi).1
              have ha : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
              simp [ha, hb]
          rw [hz, add_zero]; simp [hab.ne.symm]
        refine ⟨by unfold MemD8; rw [hsum]; rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> decide,
                by rw [hsq]; rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> norm_num⟩
      rcases hcase with rfl | rfl | rfl | rfl
      · exact hs 1 1 (Or.inl rfl) (Or.inl rfl)
      · exact hs 1 (-1) (Or.inl rfl) (Or.inr rfl)
      · exact hs (-1) 1 (Or.inr rfl) (Or.inl rfl)
      · exact hs (-1) (-1) (Or.inr rfl) (Or.inr rfl)
    · simp only [spinPlusRoots, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      obtain ⟨b, hev, rfl⟩ := hr
      refine ⟨⟨Or.inr fun i => ?_, ?_⟩, ?_⟩
      · by_cases h : b i
        · exact ⟨-1, by simp [h]; norm_num⟩
        · exact ⟨0, by simp [h]⟩
      · rcases hev with ⟨m, hm⟩
        have hsum : ∑ i : Fin 8, (if b i then (-1 / 2 : ℚ) else 1 / 2) =
            4 - ((Finset.univ.filter fun i : Fin 8 => b i = true).card : ℚ) := by
          calc ∑ i : Fin 8, (if b i then (-1 / 2 : ℚ) else 1 / 2)
              = ∑ i : Fin 8, ((1 / 2 : ℚ) - if b i = true then 1 else 0) := by
                  apply Finset.sum_congr rfl; intro i _; by_cases h : b i <;> simp [h] <;> norm_num
            _ = (∑ _i : Fin 8, (1 / 2 : ℚ)) -
                  ∑ i : Fin 8, (if b i = true then (1 : ℚ) else 0) := Finset.sum_sub_distrib _ _
            _ = 4 - ((Finset.univ.filter fun i : Fin 8 => b i = true).card : ℚ) := by
                  simp [Finset.sum_filter]; norm_num
        refine ⟨2 - m, ?_⟩
        rw [hsum, hm]; push_cast; ring
      · unfold dot8Q
        have hterm : ∀ i : Fin 8, (if b i then (-1 / 2 : ℚ) else 1 / 2) *
            (if b i then (-1 / 2 : ℚ) else 1 / 2) = 1 / 4 := by
          intro i; by_cases h : b i <;> simp [h] <;> norm_num
        simp_rw [hterm]; simp; norm_num
