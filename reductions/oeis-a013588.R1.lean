import OMAStatements.S_oeis_a013588

namespace OMA.R_oeis_a013588_R1

open Matrix OMA.S_oeis_a013588

private lemma gram_bound_real {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    A.det ^ 2 ≤ ∏ i, ∑ j, (A i j)^2 := by
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  let v : Fin m → EuclideanSpace ℝ (Fin m) := fun i => WithLp.toLp 2 (A i)
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m) := ⟨by simp⟩
  have h := b.toBasis.orientation.abs_volumeForm_apply_le v
  rw [b.toBasis.orientation.volumeForm_robust b rfl] at h
  have hv : b.toBasis.det v = A.det := by
    rw [Module.Basis.det_apply]
    change A.transpose.det = A.det
    exact det_transpose _
  rw [hv] at h
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  simpa only [sq_abs, ← Finset.prod_pow, EuclideanSpace.real_norm_sq_eq, v] using hs

private lemma gram_bound {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) :
    A.det ^ 2 ≤ ∏ i, ∑ j, (A i j)^2 := by
  have h := gram_bound_real (A.map (fun x : ℤ => (x:ℝ)))
  rw [← Int.cast_det] at h
  simp only [Matrix.map_apply] at h
  exact_mod_cast h

private lemma border {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (hM : ∀ i j, M i j = 0 ∨ M i j = 1) :
    ∃ B : Matrix (Fin (n+1)) (Fin (n+1)) ℤ,
      (∀ i j, B i j = 1 ∨ B i j = -1) ∧ B.det^2 = (2^n * M.det)^2 := by
  let U : Matrix (Fin 1) (Fin n) ℤ := fun _ _ => 1
  let V : Matrix (Fin n) (Fin 1) ℤ := fun _ _ => 1
  let W : Matrix (Fin n) (Fin n) ℤ := fun i j => 1-2*M i j
  let B := Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℤ) U V W
  let e : (Fin 1 ⊕ Fin n) ≃ Fin (n+1) := finSumFinEquiv.trans (finCongr (by omega))
  refine ⟨B.reindex e e, ?_, ?_⟩
  · intro i j
    change B (e.symm i) (e.symm j) = 1 ∨ B (e.symm i) (e.symm j) = -1
    generalize e.symm i = ii
    generalize e.symm j = jj
    rcases ii with a | a <;> rcases jj with c | c
    · exact Or.inl (by simp [B, one_apply, Subsingleton.elim a c])
    · exact Or.inl rfl
    · exact Or.inl rfl
    · change 1-2*M a c = 1 ∨ 1-2*M a c = -1
      rcases hM a c with h | h <;> norm_num [h]
  · have hw : W - V*U = (-2 : ℤ) • M := by
      ext i j
      change 1-2*M i j - (∑ _ : Fin 1, (1:ℤ)*1) = (-2:ℤ)*M i j
      simp
    simp only [Matrix.det_reindex_self, B, det_fromBlocks_one₁₁, hw, det_smul, Fintype.card_fin]
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm n 2, pow_mul, pow_mul]
    norm_num

private lemma deficit {m : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin m) ℤ)
    (hs : ∀ i j, A i j = 1 ∨ A i j = -1) :
    A.det^2 = (m:ℤ)^m ∨ (m:ℤ)^2 * A.det^2 ≤ ((m:ℤ)^2-1) * (m:ℤ)^m := by
  have rows (i : Fin m) : ∑ k, (A i k)^2 = (m:ℤ) := by
    have e (k : Fin m) : (A i k)^2=1 := by rcases hs i k with h | h <;> simp [h]
    simp [e]
  by_cases orth : ∀ i j : Fin m, i ≠ j → ∑ k, A i k * A j k = 0
  · left
    have he : A * A.transpose = (m:ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ) := by
      ext i j
      by_cases h : i = j
      · subst j
        simpa [Matrix.mul_apply, sq] using rows i
      · simpa [Matrix.mul_apply, one_apply, h] using orth i j h
    simpa only [det_mul, det_transpose,det_smul,det_one,mul_one,Fintype.card_fin,sq] using congrArg Matrix.det he
  · right
    push Not at orth
    obtain ⟨i,j,hij,hc⟩ := orth
    let c : ℤ := ∑ k, A i k * A j k
    let v : Fin m → ℤ := (m:ℤ) • A j + (-c) • A i
    let B := A.updateRow j v
    have hd : B.det = (m:ℤ) * A.det := by
      simp only [B,v,det_updateRow_add,det_updateRow_smul,updateRow_eq_self,det_updateRow_eq_zero hij,mul_zero,add_zero]
    have hv : ∑ k, (v k)^2 = (m:ℤ)*((m:ℤ)^2-c^2) := by
      calc
        _ = ∑ k, ((m:ℤ)^2 * (A j k)^2 + c^2 * (A i k)^2 -
          (2*(m:ℤ)*c)*(A i k * A j k)) := by
            apply Finset.sum_congr rfl
            intro k _
            simp [v]
            ring
        _ = _ := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
              ← Finset.mul_sum, ← Finset.mul_sum, rows, rows]
            change _ + _ - _ * c = _
            ring
    have hb (k : Fin m) (hk : k ≠ j) : ∑ l, (B k l)^2 = (m:ℤ) := by
      simpa [B, Matrix.updateRow_ne hk] using rows k
    have hj : ∑ l, (B j l)^2 = (m:ℤ)*((m:ℤ)^2-c^2) := by simpa [B] using hv
    have he : (∏ k ∈ Finset.univ.erase j, ∑ l, (B k l)^2) = (m:ℤ)^(m-1) := by
      rw [Finset.prod_congr rfl (fun k hk => hb k (Finset.ne_of_mem_erase hk))]
      simp
    have h := gram_bound B
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), he, hj, hd, mul_pow] at h
    have hm' : (m:ℤ)^(m-1)*(m:ℤ)=(m:ℤ)^m := by rw [←pow_succ, Nat.sub_add_cancel hm]
    rw [←mul_assoc, hm', mul_comm ((m:ℤ)^m)] at h
    apply h.trans
    have hc' : c ≠ 0 := hc
    have hc1 : 1 ≤ c^2 := by have := sq_pos_of_ne_zero hc'; omega
    exact mul_le_mul_of_nonneg_right (by omega) (by positivity)

private lemma missing_predecessor {n : ℕ} (d : ℤ)
    (hd : 2*((n+1:ℕ):ℤ)^2 ≤ d) (he : (2^n*d)^2 = ((n+1:ℕ):ℤ)^(n+1)) :
    ¬ IsDet01 n (d-1) := by
  rintro ⟨M,hM,hm⟩
  obtain ⟨B,hB,hdet⟩ := border M hM
  rw [hm] at hdet
  let m : ℤ := n+1
  have hmpos : 0 < m := by dsimp [m]; positivity
  change 2*m^2 ≤ d at hd
  have dpos : 0 < d := by nlinarith [sq_pos_of_pos hmpos]
  have s : 0 < (2:ℤ)^n := by positivity
  rcases deficit (Nat.succ_pos n) B hB with h | h
  · rw [hdet, ← he] at h
    have h' : (2:ℤ)^n*(d-1) < 2^n*d := by nlinarith
    nlinarith [mul_self_lt_mul_self (show 0 ≤ (2:ℤ)^n*(d-1) by exact mul_nonneg s.le (by omega)) h']
  · rw [hdet, ← he] at h
    change m^2*(2^n*(d-1))^2 ≤ (m^2-1)*(2^n*d)^2 at h
    have hb : m^2*(d-1)^2 ≤ (m^2-1)*d^2 := by
      apply le_of_mul_le_mul_left (a := ((2:ℤ)^n)^2) _ (by positivity)
      calc
        _ = m^2*(2^n*(d-1))^2 := by ring
        _ ≤ (m^2-1)*(2^n*d)^2 := h
        _ = _ := by ring
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) dpos.le, sq_pos_of_pos hmpos]

private lemma normalized_large {n : ℕ} (hn : 15 ≤ n) {d : ℤ} (hd : 0 < d)
    (he : (2^n*d)^2 = ((n+1:ℕ):ℤ)^(n+1)) : 2*((n+1:ℕ):ℤ)^2 ≤ d := by
  let m := n+1
  have h16 : 16 ≤ m := by dsimp [m]; omega
  have hpower : (4:ℤ)^m ≤ (m:ℤ)^(m-4) := calc
    _ ≤ (4:ℤ)^(2*(m-4)) := by gcongr <;> omega
    _ = (16:ℤ)^(m-4) := by rw [pow_mul]; norm_num
    _ ≤ _ := by gcongr; exact_mod_cast h16
  have hsq : ((2:ℤ)^n*(2*(m:ℤ)^2))^2 ≤ (2^n*d)^2 := calc
    _ = ((2:ℤ)^m)^2 * (m:ℤ)^4 := by dsimp [m]; rw [pow_succ]; ring
    _ = (4:ℤ)^m * (m:ℤ)^4 := by rw [←pow_mul,Nat.mul_comm m 2,pow_mul]; norm_num
    _ ≤ (m:ℤ)^(m-4) * (m:ℤ)^4 := by gcongr
    _ = (m:ℤ)^m := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    _ = _ := he.symm
  have hpos : 0 < (2:ℤ)^n := by positivity
  have hle : (2:ℤ)^n*(2*(m:ℤ)^2) ≤ 2^n*d :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
  exact le_of_mul_le_mul_left hle hpos

private lemma from_gap {n g : ℕ} {d : ℤ} (hg : 0 < g) (hgap : ¬ IsDet01 n g)
    (hd : IsDet01 n d) (hlt : (g:ℤ) < d) :
    ∃ M : Matrix (Fin n) (Fin n) ℤ, (∀ i j, M i j = 0 ∨ M i j = 1) ∧ (a n : ℤ) < M.det := by
  obtain ⟨M,hM,rfl⟩ := hd
  have h : a n ≤ g := Nat.sInf_le (s := {k : ℕ | 0 < k ∧ ¬ IsDet01 n k}) ⟨hg,hgap⟩
  exact ⟨M,hM,lt_of_le_of_lt (by exact_mod_cast h) hlt⟩

lemma attained_case {n : ℕ} (hn : 15 ≤ n) {d : ℤ} (hpos : 0 < d)
    (he : (2^n*d)^2 = ((n+1:ℕ):ℤ)^(n+1)) : (a n : ℤ) < d := by
  have hlarge := normalized_large hn hpos he
  have hc : 0 < d-1 := by
    push_cast at hlarge
    nlinarith [sq_nonneg ((n:ℤ))]
  have hcast : ((d-1).toNat : ℤ) = d-1 := Int.toNat_of_nonneg hc.le
  have hmiss : ¬ IsDet01 n ((d-1).toNat : ℤ) := by
    rw [hcast]
    exact missing_predecessor d hlarge he
  have ha : a n ≤ (d-1).toNat :=
    Nat.sInf_le (s := {k : ℕ | 0 < k ∧ ¬ IsDet01 n k}) ⟨by omega,hmiss⟩
  omega

-- The exceptional small orders.
def H1 : Prop := ∀ n : ℕ, 7 ≤ n → n < 15 → ∃ g : ℕ, ∃ d : ℤ,
  0 < g ∧ ¬ IsDet01 n g ∧ IsDet01 n d ∧ (g:ℤ) < d

-- Large orders where the normalized Hadamard bound is unattained.
def H2 : Prop := ∀ n : ℕ, 15 ≤ n →
  (∀ d : ℤ, 0 < d → IsDet01 n d → (2^n*d)^2 ≠ ((n+1:ℕ):ℤ)^(n+1)) →
  ∃ g : ℕ, ∃ d : ℤ, 0 < g ∧ ¬ IsDet01 n g ∧ IsDet01 n d ∧ (g:ℤ) < d

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a013588.main := by
  intro small other n hn
  by_cases h : n < 15
  · obtain ⟨g,d,hg,hgap,hd,hlt⟩ := small n hn h
    exact from_gap hg hgap hd hlt
  have hn' : 15 ≤ n := by omega
  by_cases unattained : ∀ d : ℤ, 0 < d → IsDet01 n d → (2^n*d)^2 ≠ ((n+1:ℕ):ℤ)^(n+1)
  · obtain ⟨g,d,hg,hgap,hd,hlt⟩ := other n hn' unattained
    exact from_gap hg hgap hd hlt
  push Not at unattained
  obtain ⟨d,hpos,hd,he⟩ := unattained
  obtain ⟨M,hM,rfl⟩ := hd
  exact ⟨M,hM,attained_case hn' hpos he⟩

end OMA.R_oeis_a013588_R1
