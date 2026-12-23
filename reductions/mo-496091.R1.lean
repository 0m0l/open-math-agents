import OMAStatements.S_mo_496091

/-!
Credit: @bigdegenenergy.
The one-root calculation in dimension two gives an indicator in degree zero.
Its defining inequalities persist under stretching. In dimension one the only
root partition is empty and the size condition forces the two weights to agree.
The assumption in dimension at least three is left open.
-/

namespace OMA.R_mo_496091_R1

open OMA.S_mo_496091 (PositiveRoot rootCoord rootWays weylShift kostkaCoeff rowStat sphericalCoeff)
open scoped BigOperators

private lemma rootWays_one (m : ℕ) (β : Fin 1 → ℤ) :
    rootWays m β = if m = 0 ∧ β 0 = 0 then 1 else 0 := by
  classical
  have hempty : ∀ p : PositiveRoot 1, False := by
    rintro ⟨⟨i,j⟩,h⟩
    fin_cases i <;> fin_cases j <;> exact (lt_irrefl _ h)
  let a : PositiveRoot 1 → Fin (m+1) := fun _ => 0
  have hu : (Finset.univ : Finset (PositiveRoot 1)) = ∅ := by
    ext p
    exact (hempty p).elim
  have ha : ∀ b : PositiveRoot 1 → Fin (m+1), b = a := by
    intro b
    funext p
    exact (hempty p).elim
  have hf : (Finset.univ : Finset (PositiveRoot 1 → Fin (m+1))) = {a} := by
    ext b
    simp [ha b]
  unfold rootWays
  rw [hf]
  simp only [hu, Finset.sum_empty, Fin.forall_fin_one]
  by_cases h : m = 0 ∧ β 0 = 0
  · obtain ⟨rfl, hb⟩ := h
    simp [hb]
  · rw [if_neg h]
    have nh : ¬ (0 = m ∧ 0 = β 0) := fun ⟨hm,hb⟩ => h ⟨hm.symm,hb.symm⟩
    simp [nh]

private lemma spherical_one (lam mu : Fin 1 → ℕ) (r : ℕ) (k : ℤ)
    (hr : lam 0 = r) (hk : (lam 0 : ℤ) - mu 0 = k) (N d : ℕ) :
    sphericalCoeff lam mu r k N d = if d = 0 then 1 else 0 := by
  classical
  have he : (mu 0 : ℤ) + ((N : ℤ) - 1) * r + k = (N : ℤ) * lam 0 := by
    rw [← hr, ← hk]
    ring
  have hnon : ¬ ∃ i : Fin 1, (mu i : ℤ) + ((N : ℤ) - 1) * r + k < 0 := by
    rw [Fin.exists_fin_one, he]
    exact not_lt_of_ge (by positivity)
  have hperm : ∀ σ : Equiv.Perm (Fin 1), σ = 1 := by
    intro σ
    apply Equiv.ext
    intro i
    exact Subsingleton.elim _ _
  have hs : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by
    ext σ
    simp [hperm σ]
  simp only [sphericalCoeff, hnon, if_false, rowStat, Fin.sum_univ_one,
    Fin.val_zero, Nat.cast_zero, zero_mul, sub_self, zero_sub, kostkaCoeff]
  rw [hs, Finset.sum_singleton]
  by_cases hd : d = 0
  · subst d
    simp [rootWays_one, he]
  · have hn : -(d : ℤ) < 0 := by omega
    simp [hd, hn]

private lemma rootWays_two (m : ℕ) (β : Fin 2 → ℤ) :
    rootWays m β = if β 0 = m ∧ β 1 = -(m : ℤ) then 1 else 0 := by
  classical
  let p : PositiveRoot 2 := ⟨(0,1), by decide⟩
  have hp : ∀ q : PositiveRoot 2, q = p := by
    rintro ⟨⟨i,j⟩,h⟩
    fin_cases i <;> fin_cases j <;> first | rfl | exact (by contradiction)
  have hs : (Finset.univ : Finset (PositiveRoot 2)) = {p} := by
    ext q
    simp [hp q]
  have h0 : rootCoord p 0 = 1 := by decide
  have h1 : rootCoord p 1 = -1 := by decide
  unfold rootWays
  simp only [hs, Finset.sum_singleton, Fin.forall_fin_two, h0, h1, mul_one,
    mul_neg, and_assoc]
  let a : PositiveRoot 2 → Fin (m+1) := fun _ => ⟨m, Nat.lt_succ_self _⟩
  have ha : ∀ b : PositiveRoot 2 → Fin (m+1), (b p).val = m → b = a := by
    intro b hb
    funext q
    rw [hp q]
    exact Fin.ext hb
  split_ifs with h
  · have hset : (Finset.univ.filter fun b : PositiveRoot 2 → Fin (m+1) =>
        (b p).val = m ∧ ((b p).val : ℤ) = β 0 ∧ -((b p).val : ℤ) = β 1) = {a} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · exact fun hb => ha b hb.1
      · rintro rfl
        exact ⟨rfl, h.1.symm, h.2.symm⟩
    rw [hset, Finset.card_singleton]
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact h ⟨by rw [← hb.2.1, hb.1], by rw [← hb.2.2, hb.1]⟩

private lemma kostka_two (L E : Fin 2 → ℤ) (hs : L 0 + L 1 = E 0 + E 1)
    (hl : L 1 ≤ L 0) (he : E 1 ≤ E 0) (d : ℕ) :
    kostkaCoeff L E (E 1 - L 1 - d) =
      if d = 0 ∧ L 1 ≤ E 1 then 1 else 0 := by
  classical
  let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hτ0 : τ 0 = 1 := by decide
  have hτ1 : τ 1 = 0 := by decide
  have hτ : τ ≠ 1 := by decide
  have hsign : (Equiv.Perm.sign τ : ℤ) = -1 := by
    rw [Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
    rfl
  have hperms : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, τ} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hne : σ 0 ≠ σ 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (σ.injective h)
    have values (i : Fin 2) : i = 0 ∨ i = 1 := by
      fin_cases i <;> decide
    rcases values (σ 0) with h | h
    · left
      have h' : σ 1 = 1 := (values (σ 1)).resolve_left (fun hh => hne (h.trans hh.symm))
      apply Equiv.ext
      intro i
      fin_cases i
      · exact h
      · exact h'
    · right
      have h' : σ 1 = 0 := (values (σ 1)).resolve_right (fun hh => hne (h.trans hh.symm))
      apply Equiv.ext
      intro i
      fin_cases i
      · exact h.trans hτ0.symm
      · exact h'.trans hτ1.symm
  have hw0 : weylShift (0 : Fin 2) = 1 := by decide
  have hw1 : weylShift (1 : Fin 2) = 0 := by decide
  unfold kostkaCoeff
  split_ifs with hm hd hd
  · omega
  · rfl
  all_goals
    rw [hperms, Finset.sum_insert (by simpa using Ne.symm hτ), Finset.sum_singleton]
    simp only [map_one, Units.val_one, one_mul, hsign, rootWays_two, Equiv.Perm.one_apply,
      hτ0, hτ1, hw0, hw1, Int.toNat_of_nonneg (le_of_not_gt hm), zero_add, add_zero]
    have hswap : ¬ (L 1 - (E 0 + 1) = E 1 - L 1 - (d : ℤ) ∧
        L 0 + 1 - E 1 = -(E 1 - L 1 - (d : ℤ))) := by omega
    rw [if_neg hswap]
    first
    | rw [if_pos (show L 0 + 1 - (E 0 + 1) = E 1 - L 1 - (d : ℤ) ∧
          L 1 - E 1 = -(E 1 - L 1 - (d : ℤ)) by omega)]; norm_num
    | rw [if_neg (show ¬ (L 0 + 1 - (E 0 + 1) = E 1 - L 1 - (d : ℤ) ∧
          L 1 - E 1 = -(E 1 - L 1 - (d : ℤ))) by omega)]; norm_num

/-- In dimension two the normalized polynomial is either zero or the constant one. -/
def H1 : Prop :=
    ∀ (lam mu : Fin 2 → ℕ), Antitone lam → Antitone mu →
      ∀ (r : ℕ) (k : ℤ), (∑ i, lam i) = r * 2 →
      (∑ i, (lam i : ℤ)) - (∑ i, (mu i : ℤ)) = k * 2 →
      ∀ (N d : ℕ), sphericalCoeff lam mu r k N d =
        if d = 0 ∧ 0 ≤ (mu 1 : ℤ) + ((N : ℤ) - 1) * r + k ∧
          (mu 0 : ℤ) - mu 1 ≤ (N : ℤ) * ((lam 0 : ℤ) - lam 1) then 1 else 0

/-- The remaining higher-dimensional eventual monotonicity problem. -/
def H2 : Prop :=
    ∀ (n : ℕ), 3 ≤ n → ∀ (lam mu : Fin n → ℕ), Antitone lam → Antitone mu →
      ∀ (r : ℕ) (k : ℤ), (∑ i, lam i) = r * n →
      (∑ i, (lam i : ℤ)) - (∑ i, (mu i : ℤ)) = k * n →
      ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ d : ℕ,
        sphericalCoeff lam mu r k N d ≤ sphericalCoeff lam mu r k (N + 1) d

lemma rank_two_formula : H1 := by
  intro lam mu hlam hmu r k hr hk N d
  let L : Fin 2 → ℤ := fun i => (N : ℤ) * lam i
  let E : Fin 2 → ℤ := fun i => (mu i : ℤ) + ((N : ℤ) - 1) * r + k
  have hl : L 1 ≤ L 0 := mul_le_mul_of_nonneg_left (by exact_mod_cast hlam (by decide : (0 : Fin 2) ≤ 1)) (by positivity)
  have he : E 1 ≤ E 0 := by
    have h : (mu 1 : ℤ) ≤ mu 0 := by exact_mod_cast hmu (by decide : (0 : Fin 2) ≤ 1)
    dsimp [E]
    omega
  have hr' : (lam 0 : ℤ) + lam 1 = (r : ℤ) * 2 := by
    rw [Fin.sum_univ_two] at hr
    exact_mod_cast hr
  have hs : L 0 + L 1 = E 0 + E 1 := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at hk
    dsimp [L, E]
    linear_combination (N - 1 : ℤ) * hr' + hk
  have hn : (∃ i, E i < 0) ↔ E 1 < 0 := by
    rw [Fin.exists_fin_two]
    omega
  have hrow (x : Fin 2 → ℤ) : rowStat x = x 1 := by
    simp [rowStat, Fin.sum_univ_two]
  have hdom : L 1 ≤ E 1 ↔ (mu 0 : ℤ) - mu 1 ≤ (N : ℤ) * ((lam 0 : ℤ) - lam 1) := by
    have hL : L 0 - L 1 = (N : ℤ) * ((lam 0 : ℤ) - lam 1) := by simp [L, mul_sub]
    have hE : E 0 - E 1 = (mu 0 : ℤ) - mu 1 := by dsimp [E]; ring
    rw [← hL, ← hE]
    omega
  change (if ∃ i, E i < 0 then 0 else kostkaCoeff L E (rowStat E - rowStat L - d)) = _
  simp only [hn, hrow, kostka_two L E hs hl he, hdom]
  change (if E 1 < 0 then 0 else if d = 0 ∧ _ then 1 else 0) =
    (if d = 0 ∧ 0 ≤ E 1 ∧ _ then 1 else 0)
  by_cases h : E 1 < 0
  · simp [h, not_le_of_gt h]
  · simp [h, le_of_not_gt h]

theorem main : H1 → H2 → type_of% @OMA.S_mo_496091.main := by
  intro h1 h2 n hn
  rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | h
  · intro lam mu _ _ r k hr hk
    simp only [Fin.sum_univ_one, Nat.cast_one, mul_one] at hr hk
    refine ⟨1, le_rfl, fun N _ d => ?_⟩
    rw [spherical_one lam mu r k hr hk, spherical_one lam mu r k hr hk]
  · intro lam mu hl hm r k hr hk
    refine ⟨1, le_rfl, fun N _ d => ?_⟩
    rw [h1 lam mu hl hm r k hr hk, h1 lam mu hl hm r k hr hk]
    have hgap : 0 ≤ (lam 0 : ℤ) - lam 1 := by
      exact sub_nonneg.mpr (by exact_mod_cast hl (by decide : (0 : Fin 2) ≤ 1))
    push_cast
    split_ifs with hp hnext hnext
    · rfl
    · exfalso
      apply hnext
      refine ⟨hp.1, ?_, ?_⟩
      · nlinarith [hp.2.1, show 0 ≤ (r : ℤ) by positivity]
      · exact hp.2.2.trans (mul_le_mul_of_nonneg_right (by omega) hgap)
    · norm_num
    · rfl
  · exact h2 n h

end OMA.R_mo_496091_R1
