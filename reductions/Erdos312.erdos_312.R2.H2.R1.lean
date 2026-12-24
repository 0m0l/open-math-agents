import OMAReductions.R_Erdos312_erdos_312_R2

/-!
A finite extremal problem for reduced multisets. A block of p copies of 1/d
can be replaced by 1/(d/p) whenever p divides d. Each such move decreases
the number of terms and every subsum lifts by expanding the block.
-/

namespace OMA.R_Erdos312_erdos_312_R2_H2_R1

/-- Compression by merging equal fractions, retaining a lift of each subsum. -/
def H1 : Prop :=
  ∀ (D n : ℕ) (a : Fin n → ℕ) (T : Finset (Fin n)),
    (∀ i ∈ T, 0 < a i ∧ a i < D) →
    ∃ (r : ℕ) (b : Fin r → ℕ), (∀ i, 0 < b i ∧ b i < D) ∧ (∀ i : Fin r, ∀ p : ℕ, 1 < p → p ∣ b i →
      (Finset.univ.filter fun j => b j = b i).card < p) ∧
      (∑ i ∈ Finset.univ, (b i : ℚ)⁻¹) = (∑ i ∈ T, (a i : ℚ)⁻¹) ∧
      ∀ U : Finset (Fin r), ∃ V ⊆ T, (∑ i ∈ V, (a i : ℚ)⁻¹) = (∑ i ∈ U, (b i : ℚ)⁻¹)

/-- Linear bound in the bit length for reduced multisets avoiding the top
dyadic interval below and including one. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ (m : ℕ), 1 ≤ m → ∀ (r : ℕ) (b : Fin r → ℕ),
    (∀ i, 0 < b i ∧ b i < 2 ^ m) → (∀ i : Fin r, ∀ p : ℕ, 1 < p → p ∣ b i →
      (Finset.univ.filter fun j => b j = b i).card < p) →
    (∀ U : Finset (Fin r), (∑ i ∈ U, (b i : ℚ)⁻¹) ≤ 1 →
      (1 : ℚ) / 2 ^ m ≤ 1 - (∑ i ∈ U, (b i : ℚ)⁻¹)) →
    (∑ i ∈ Finset.univ, (b i : ℚ)⁻¹) ≤ (C : ℚ) * m

theorem main : H1 → H2 → OMA.R_Erdos312_erdos_312_R2.H2 := by
  rintro compress ⟨C, bound⟩
  let L := C + 1
  refine ⟨2 * L, by unfold L; omega, ?_⟩
  intro K hK
  refine ⟨0, ?_⟩
  intro n a _ htotal
  let mass (f : Fin n → ℕ) (U : Finset (Fin n)) : ℚ := ∑ i ∈ U, (f i : ℚ)⁻¹
  change (K : ℚ) < mass a Finset.univ at htotal
  let F := Finset.univ.powerset.filter fun U => mass a U ≤ 1
  have hne : F.Nonempty := ⟨∅, by simp [F, mass]⟩
  obtain ⟨S, hs, hmax⟩ := F.exists_max_image (mass a) hne
  have hs1 := (Finset.mem_filter.mp hs).2
  have best (U : Finset (Fin n)) (hu : mass a U ≤ 1) : mass a U ≤ mass a S :=
    hmax U (by simp [F, hu])
  refine ⟨S, ?_, hs1⟩
  change (2 : ℚ) ^ K * (1 - mass a S) ^ (2 * L) < 1
  let m := max 1 (K / L)
  have hm : 1 ≤ m := le_max_left _ _
  have hL : 0 < L := Nat.succ_pos _
  have hk : K ≤ m * (2 * L) := by
    have h := Nat.div_add_mod K L
    have hr := Nat.mod_lt K hL
    have ht : K / L + 1 ≤ m * 2 := by unfold m; omega
    have := Nat.mul_le_mul_right L ht
    rw [Nat.add_mul, one_mul, Nat.mul_comm (K / L)] at this
    rw [← Nat.mul_assoc]
    omega
  have gap : 1 - mass a S < 1 / (2 : ℚ) ^ m := by
    by_contra! hg
    let T := (Finset.univ \ S).filter fun i => 0 < a i
    have big (i : Fin n) (hi : i ∈ T) : 0 < a i ∧ a i < 2 ^ m := by
      obtain ⟨hi', hp⟩ := Finset.mem_filter.mp hi
      have hn := (Finset.mem_sdiff.mp hi').2
      refine ⟨hp, ?_⟩
      by_contra! he
      have hw : (a i : ℚ)⁻¹ ≤ 1 / (2 : ℚ) ^ m := by
        rw [← one_div]
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast he)
      have eq : mass a (insert i S) = (a i : ℚ)⁻¹ + mass a S :=
        Finset.sum_insert hn
      have hb := best (insert i S) (by linarith)
      have pos : 0 < (a i : ℚ)⁻¹ := by positivity
      linarith
    have split : mass a T + mass a S = mass a Finset.univ := by
      unfold mass
      unfold T
      rw [Finset.sum_filter]
      convert Finset.sum_sdiff (Finset.subset_univ S) (f := fun i => (a i : ℚ)⁻¹) using 2
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : 0 < a i
      · simp [h]
      · simp [show a i = 0 by omega]
    obtain ⟨r,b,hb,red,eq,liftSum⟩ := compress (2 ^ m) n a T big
    by_cases hsmall : m = 1
    · have empty : T = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        have hi' := big i hi
        rw [hsmall, pow_one] at hi'
        have one : a i = 1 := by omega
        have h := best {i} (by simp [mass, one])
        rw [show mass a {i} = 1 by simp [mass, one]] at h
        linarith [show (0 : ℚ) < 1 / 2 ^ m by positivity]
      rw [empty, show mass a ∅ = 0 by simp [mass]] at split
      linarith [show (1 : ℚ) ≤ K by exact_mod_cast hK]
    have hbound := bound m hm r b hb red (by
      intro U hu
      obtain ⟨V, _, hv⟩ := liftSum U
      rw [← hv] at hu ⊢
      unfold mass at hg best
      linarith [best V hu])
    have hmK : C * m + 1 ≤ K := by
      have em : m = K / L := by unfold m at *; omega
      have h : m * L ≤ K := em.symm ▸ Nat.div_mul_le_self K L
      unfold L at h
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm] at h
      omega
    unfold mass at split
    linarith [show (C : ℚ) * m + 1 ≤ K by exact_mod_cast hmK]
  have hp := pow_lt_pow_left₀ gap (sub_nonneg.mpr hs1) (show 2 * L ≠ 0 by omega)
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_left hp (by positivity : (0 : ℚ) < 2 ^ K))
  rw [div_pow, one_pow, ← pow_mul, ← div_eq_mul_one_div]
  exact (div_le_one (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) hk)

end OMA.R_Erdos312_erdos_312_R2_H2_R1
