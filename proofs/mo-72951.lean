import OMAStatements.S_mo_72951
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_72951.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Northcott finiteness and exact cardinality (2B + 1)^n
    intro n B
    let S : Set ℤ := Set.Icc (-(B : ℤ)) (B : ℤ)
    have hfinS : S.Finite := Set.finite_Icc _ _
    have hfin_eq : {v : Fin n → ℤ | ∀ i : Fin n, |v i| ≤ (B : ℤ)} =
        Set.pi Set.univ (fun _ : Fin n ↦ S) := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, S, Set.mem_Icc, abs_le]
    have hfin : {v : Fin n → ℤ | ∀ i : Fin n, |v i| ≤ (B : ℤ)}.Finite := by
      rw [hfin_eq]; exact Set.Finite.pi fun _ ↦ hfinS
    refine ⟨hfin, ?_⟩
    let F : Finset ℤ := Finset.Icc (-(B : ℤ)) (B : ℤ)
    have hFcard : F.card = 2 * B + 1 := by
      rw [Int.card_Icc]; omega
    let e : {v : Fin n → ℤ // ∀ i : Fin n, |v i| ≤ (B : ℤ)} ≃ (Fin n → F) :=
      { toFun := fun v i ↦ ⟨v.1 i, Finset.mem_Icc.mpr (abs_le.mp (v.2 i))⟩
        invFun := fun f ↦ ⟨fun i ↦ (f i).1, fun i ↦ abs_le.mpr (Finset.mem_Icc.mp (f i).2)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    haveI : Fintype {v : Fin n → ℤ // ∀ i : Fin n, |v i| ≤ (B : ℤ)} := Fintype.ofEquiv _ e.symm
    rw [Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe, hFcard, Fintype.card_fin]
  · -- 2. Northcott transfer via H(x) < c * Hbar(x)
    intro C H Hbar c B hc hlt hnorth
    refine (hnorth (c * B)).subset fun x hx ↦ ?_
    have h1 : H x < c * Hbar x := hlt x
    have h2 : c * Hbar x ≤ c * B := mul_le_mul_of_nonneg_left hx hc.le
    exact (lt_of_lt_of_le h1 h2).le
  · -- 3. Weighted-projective invariance of genus-2 Igusa ratios
    intro K _ lam J2 J6 J10 hlam hJ10
    have hl10 : lam ^ 10 ≠ 0 := pow_ne_zero 10 hlam
    constructor
    · field_simp [hl10, hJ10]
    · field_simp [hl10, hJ10]
  · -- 4. Dimension comparison 3g - 3 vs g(g+1)/2 (Schottky gap)
    intro g hg
    have hmul : 2 * (g * (g + 1) / 2) = g * (g + 1) := by
      have hev : 2 ∣ g * (g + 1) := by
        rcases Nat.even_or_odd g with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (k + k + 1), by ring⟩
        · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
      omega
    constructor
    · constructor
      · intro heq
        have hq : 2 * (3 * g - 3) = g * (g + 1) := by omega
        have h3g : 3 ≤ 3 * g := by omega
        have hqz : 2 * (3 * (g : ℤ) - 3) = (g : ℤ) * ((g : ℤ) + 1) := by
          zify [h3g] at hq; linarith
        have hfact : ((g : ℤ) - 2) * ((g : ℤ) - 3) = 0 := by linarith
        rcases mul_eq_zero.mp hfact with h2 | h3 <;> omega
      · rintro (rfl | rfl) <;> decide
    · intro h4
      have h3g : 3 ≤ 3 * g := by omega
      have hlt_n : 2 * (3 * g - 3) < g * (g + 1) := by
        zify [h3g]
        have hgz : (4 : ℤ) ≤ (g : ℤ) := by exact_mod_cast h4
        nlinarith
      omega
