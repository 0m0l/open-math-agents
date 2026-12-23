import OMAStatements.S_mo_270070

open OMA.S_mo_270070
open PowerSeries SectionsMO
open scoped Classical
namespace SectionProof
variable {N : ℕ}

lemma section_eq (P : Graph N → Prop) : cut P = flags P := by
  ext x
  constructor
  · rintro ⟨⟨hx, hs, ht, _⟩, h⟩
    refine ⟨hx, hs, ht, ?_⟩
    intro R hR
    by_contra bad
    exact hR ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hx i)).mp h R
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, bad⟩))
  · rintro ⟨hx, hs, ht, hp⟩
    refine ⟨⟨hx, hs, ht, fun _ _ => trivial⟩, Finset.sum_eq_zero ?_⟩
    intro R hR
    exact Classical.byContradiction fun h => (Finset.mem_filter.mp hR).2 (hp R h)

lemma block_nc (k : ℕ) : nc (block N k) := by
  unfold nc block
  simp only [Set.mem_ofPred_eq]
  constructor
  · constructor
    · intro i
      exact Or.inl rfl
    · rintro i j (h | ⟨h, g⟩)
      · exact Or.inl h.symm
      · exact Or.inr ⟨g, h⟩
    · intro i j l h g
      rcases h with rfl | h
      · exact g
      rcases g with rfl | g
      · exact Or.inr h
      exact Or.inr ⟨h.1, g.2⟩
  · intro a b c d hab hbc hcd hac hbd
    exact Or.inr ⟨(hac.resolve_left (ne_of_lt (lt_trans hab hbc))).1,
      (hbd.resolve_left (ne_of_lt (lt_trans hbc hcd))).1⟩

lemma mono_block {i j : ℕ} (h : i ≤ j) : block N i ⊆ block N j := by
  rintro p (h' | ⟨h₁,h₂⟩)
  · exact Or.inl h'
  · exact Or.inr ⟨lt_of_lt_of_le h₁ h, lt_of_lt_of_le h₂ h⟩

lemma strict_block {k n : ℕ} (hk : 0 < k) (hn : n ≤ N) :
    block N k ⊂ block N n ↔ k < n := by
  constructor
  · intro h
    exact lt_of_not_ge fun e => h.2 (mono_block e)
  · intro h
    refine ⟨mono_block h.le, ?_⟩
    intro sub
    have a : (⟨0, by omega⟩, ⟨k, by omega⟩) ∈ block N n := Or.inr ⟨by change 0 < n; omega, h⟩
    have b := sub a
    simp [block, Fin.ext_iff, hk.ne] at b

lemma diagonal (f : PowerSeries ℚ) (hf : constantCoeff f = 0) (n : ℕ) :
    coeff n (f ^ n) = (coeff 1 f) ^ n := by
  obtain ⟨u, rfl⟩ := X_dvd_iff.mpr hf
  rw [mul_pow, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
    coeff_zero_eq_constantCoeff, map_pow]
  have h : coeff 1 (X * u) = constantCoeff u := by
    simpa [coeff_zero_eq_constantCoeff] using coeff_X_pow_mul' u 1 1
  rw [h]

lemma triangular (f g : PowerSeries ℚ) (hf : constantCoeff f = 0)
    (hg : g.subst f = X) (n : ℕ) :
    (∑ k ∈ Finset.range n, coeff k g * coeff n (f ^ k)) +
    coeff n g * (coeff 1 f) ^ n = if n = 1 then 1 else 0 := by
  have h := congrArg (coeff n) hg
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hf), coeff_X,
    finsum_eq_sum_of_support_subset _ (s := Finset.range (n+1)) ?_,
    Finset.sum_range_succ, diagonal f hf] at h
  · simpa only [smul_eq_mul] using h
  · intro k hk
    apply Finset.mem_range.mpr
    by_contra! hle
    obtain ⟨u, rfl⟩ := X_dvd_iff.mpr hf
    apply hk
    dsimp only
    rw [mul_pow, coeff_X_pow_mul', if_neg (by omega), smul_zero]

lemma path_formula (f g : PowerSeries ℚ) (hf : constantCoeff f = 0)
    (ha : coeff 1 f ≠ 0) (hg : g.subst f = X) (h0 : constantCoeff g = 0)
    (n : ℕ) (hn : n ≤ N) :
    (n.factorial : ℚ) * coeff n g = paths N f n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [paths, eq_div_iff (pow_ne_zero n ha), eq_sub_iff_add_eq]
    have ht := triangular f g hf hg n
    have hs : (∑ k ∈ Finset.range n, if _h : k < n then
        if 0 < k ∧ block N k ⊂ block N n then
          (paths N f k / (k.factorial : ℚ)) * coeff n (f ^ k) * n.factorial
        else 0 else 0) =
        (∑ k ∈ Finset.range n, coeff k g * coeff n (f ^ k)) * n.factorial := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro k hk
      have hkn := Finset.mem_range.mp hk
      rw [dif_pos hkn]
      by_cases hpos : 0 < k
      · rw [if_pos ⟨hpos, (strict_block hpos hn).mpr hkn⟩,
          ← ih k hkn (by omega), mul_comm (k.factorial : ℚ),
          mul_div_cancel_right₀ _ (by positivity)]
      · have : k = 0 := by omega
        simp [this, coeff_zero_eq_constantCoeff, h0]
    rw [hs, add_comm, mul_assoc, mul_comm (n.factorial : ℚ), ← add_mul, ht]
    by_cases e : n = 1 <;> simp [e]

end SectionProof

open SectionProof
theorem OMA.solution : type_of% @OMA.S_mo_270070.main := by
  intro N
  refine ⟨section_eq _, section_eq _, section_eq _, section_eq _, ?_,
    fun k n hk _ _ hn => strict_block hk hn, ?_⟩
  · rw [section_eq, section_eq]
    rintro x ⟨hx, hs, ht, hp⟩
    refine ⟨hx, hs, ht, ?_⟩
    intro R hR
    obtain ⟨k, _, _, rfl⟩ := hp R hR
    exact block_nc k
  · intro f hf ha
    have hu := isUnit_iff_ne_zero.mpr ha
    have h0 := constantCoeff_substInvOfIsUnit f hu
    have hg := subst_substInvOfIsUnit_left f hf hu
    exact ⟨_, h0, hg, subst_substInvOfIsUnit_right f hf hu, path_formula f _ hf ha hg h0⟩

