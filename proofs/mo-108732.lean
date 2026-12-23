import OMAStatements.S_mo_108732
import Mathlib.Tactic

namespace OMA.S_mo_108732_sol

open OMA.S_mo_108732

private lemma half_two {K V : Type*} [Field K] [CharZero K] [AddCommGroup V]
    [Module K V] (v : V) : (2 : K)⁻¹ • (v + v) = v := by
  rw [← two_smul K v, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : K) ≠ 0), one_smul]

private lemma part1 {K A L : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]
    [AddCommGroup L] [Module K L]
    (τ : A →ₗ[K] A) (ρ : L → A)
    (hττ : ∀ a : A, τ (τ a) = a)
    (hτmul : ∀ a b : A, τ (a * b) = τ b * τ a)
    (hτρ : ∀ x : L, τ (ρ x) = -ρ x) :
    (∀ (x : L) (a : A), τ (ρ x * a - a * ρ x) = ρ x * τ a - τ a * ρ x) ∧
    IsCompl (LinearMap.ker (τ - 1)) (LinearMap.ker (τ + 1)) ∧
    (∀ φ : L →ₗ[K] A,
      ∃! p : (L →ₗ[K] A) × (L →ₗ[K] A),
        (∀ x, τ (p.1 x) = p.1 x) ∧
        (∀ x, τ (p.2 x) = -p.2 x) ∧
        ∀ x, φ x = p.1 x + p.2 x) := by
  have split_sum (a : A) :
      (2 : K)⁻¹ • (a + τ a) + (2 : K)⁻¹ • (a - τ a) = a := by
    rw [← smul_add, show a + τ a + (a - τ a) = a + a by abel, half_two]
  have sym (a : A) : τ ((2 : K)⁻¹ • (a + τ a)) = (2 : K)⁻¹ • (a + τ a) := by
    rw [map_smul, map_add, hττ, add_comm]
  have skew (a : A) : τ ((2 : K)⁻¹ • (a - τ a)) = -((2 : K)⁻¹ • (a - τ a)) := by
    rw [map_smul, map_sub, hττ, ← smul_neg, neg_sub]
  refine ⟨?_, ?_, ?_⟩
  · intro x a
    rw [map_sub, hτmul, hτmul, hτρ]
    noncomm_ring
  · rw [isCompl_iff, disjoint_iff, codisjoint_iff, Submodule.eq_bot_iff, Submodule.eq_top_iff']
    refine ⟨?_, ?_⟩
    · intro a ⟨ha, hb⟩
      have ha' : τ a - a = 0 := LinearMap.mem_ker.mp (show a ∈ LinearMap.ker (τ - 1) from ha)
      have hb' : τ a + a = 0 := LinearMap.mem_ker.mp (show a ∈ LinearMap.ker (τ + 1) from hb)
      rw [sub_eq_zero.mp ha'] at hb'
      simpa only [hb', smul_zero] using (half_two (K := K) a).symm
    · intro a
      rw [← split_sum a]
      refine Submodule.add_mem_sup ?_ ?_
      · apply LinearMap.mem_ker.mpr
        exact sub_eq_zero.mpr (sym a)
      · apply LinearMap.mem_ker.mpr
        change τ ((2 : K)⁻¹ • (a - τ a)) + (2 : K)⁻¹ • (a - τ a) = 0
        rw [skew, neg_add_cancel]
  · intro φ
    refine ⟨((2 : K)⁻¹ • (φ + τ ∘ₗ φ), (2 : K)⁻¹ • (φ - τ ∘ₗ φ)), ⟨?_, ?_, ?_⟩, ?_⟩
    · intro x
      exact sym (φ x)
    · intro x
      exact skew (φ x)
    · intro x
      exact (split_sum (φ x)).symm
    · rintro ⟨p, q⟩ ⟨hp, hq, hsum⟩
      have hsum' (x : L) : φ x = p x + q x := hsum x
      have hτsum (x : L) : τ (φ x) = p x - q x := by
        rw [hsum' x, map_add, hp x, hq x, sub_eq_add_neg]
      apply Prod.ext
      · apply LinearMap.ext
        intro x
        change p x = (2 : K)⁻¹ • (φ x + τ (φ x))
        rw [hτsum x, hsum' x, show p x + q x + (p x - q x) = p x + p x by abel, half_two]
      · apply LinearMap.ext
        intro x
        change q x = (2 : K)⁻¹ • (φ x - τ (φ x))
        rw [hτsum x, hsum' x, show p x + q x - (p x - q x) = q x + q x by abel, half_two]

private lemma card_even_of_involution {S : Type*} [DecidableEq S] (σ : S → S)
    (hσσ : Function.Involutive σ) :
    ∀ n (t : Finset S), t.card = n → (∀ i ∈ t, σ i ∈ t ∧ σ i ≠ i) → Even t.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t ht hinv
    rcases t.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    · obtain ⟨hmem, hne⟩ := hinv i hi
      let u := (t.erase i).erase (σ i)
      have hu : u.card + 1 = (t.erase i).card :=
        Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hne, hmem⟩)
      have ht' := Finset.card_erase_add_one hi
      have hpair : u.card + 2 = t.card := by omega
      have hsmall : u.card < n := by omega
      have hclosed : ∀ j ∈ u, σ j ∈ u ∧ σ j ≠ j := by
        intro j hj
        have ⟨hjσi, hju⟩ := Finset.mem_erase.mp (show j ∈ (t.erase i).erase (σ i) from hj)
        have ⟨hji, hjt⟩ := Finset.mem_erase.mp hju
        obtain ⟨hσjt, hσj⟩ := hinv j hjt
        refine ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hσjt⟩⟩, hσj⟩
        · exact fun h => hji (hσσ.injective h)
        · exact fun h => hjσi ((hσσ j).symm.trans (congrArg σ h))
      rw [← hpair]
      exact (ih u.card hsmall u rfl hclosed).add (by decide)

private lemma part2 {K S : Type*} [Field K] [CharZero K] [Fintype S] [DecidableEq S]
    (σ : S → S) (hσσ : Function.Involutive σ) :
    let M := signedPermMat K σ
    let Palt := (2 : K)⁻¹ • ((1 : Matrix S S K) - M)
    let Psym := (2 : K)⁻¹ • ((1 : Matrix S S K) + M)
    let nFix := (Finset.univ.filter fun i : S => σ i = i).card
    let nMov := (Finset.univ.filter fun i : S => σ i ≠ i).card
    M * M = 1 ∧
    Palt * Palt = Palt ∧ Psym * Psym = Psym ∧
    Palt * Psym = 0 ∧ Psym * Palt = 0 ∧ Palt + Psym = 1 ∧
    Even nMov ∧
    Palt.trace = ((nFix + nMov / 2 : ℕ) : K) ∧
    Psym.trace = ((nMov / 2 : ℕ) : K) ∧
    (nFix + nMov / 2) + nMov / 2 = Fintype.card S ∧
    ((Psym = 0 ↔ ∀ i : S, σ i = i) ∧ (nMov / 2 = 0 ↔ ∀ i : S, σ i = i)) := by
  intro M Palt Psym nFix nMov
  have h2 : (2 : K) ≠ 0 := by norm_num
  have hMM : M * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
    · simp [M, signedPermMat, Matrix.one_apply, hσσ i, eq_comm]
    · intro k _ hk
      simp [M, signedPermMat, hk]
    · simp
  have hscale : (2 : K)⁻¹ * (2 : K)⁻¹ * 2 = (2 : K)⁻¹ := by
    rw [mul_assoc, inv_mul_cancel₀ h2, mul_one]
  have hPalt2 : Palt * Palt = Palt := by
    dsimp [Palt]
    have hsq : ((1 : Matrix S S K) - M) * (1 - M) = (2 : K) • (1 - M) := by
      simp only [mul_sub, sub_mul, one_mul, mul_one, hMM, two_smul]
      abel
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq, smul_smul, hscale]
  have hPsym2 : Psym * Psym = Psym := by
    dsimp [Psym]
    have hsq : ((1 : Matrix S S K) + M) * (1 + M) = (2 : K) • (1 + M) := by
      simp only [mul_add, add_mul, one_mul, mul_one, hMM, two_smul]
      abel
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq, smul_smul, hscale]
  have hPaltPsym : Palt * Psym = 0 := by
    dsimp [Palt, Psym]
    have hprod : ((1 : Matrix S S K) - M) * (1 + M) = 0 := by
      simp only [mul_add, sub_mul, one_mul, mul_one, hMM]
      abel
    rw [Matrix.smul_mul, Matrix.mul_smul, hprod, smul_zero, smul_zero]
  have hPsymPalt : Psym * Palt = 0 := by
    dsimp [Palt, Psym]
    have hprod : ((1 : Matrix S S K) + M) * (1 - M) = 0 := by
      simp only [mul_sub, add_mul, one_mul, mul_one, hMM]
      abel
    rw [Matrix.smul_mul, Matrix.mul_smul, hprod, smul_zero, smul_zero]
  have hsum : Palt + Psym = 1 := by
    dsimp [Palt, Psym]
    rw [← smul_add, show (1 : Matrix S S K) - M + (1 + M) = 1 + 1 by abel, half_two]
  have heven : Even nMov := by
    apply card_even_of_involution σ hσσ nMov _ rfl
    intro i hi
    have hne := (Finset.mem_filter.mp hi).2
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hne (hσσ.injective h)⟩, hne⟩
  have hcard : nFix + nMov = Fintype.card S := by
    dsimp [nFix, nMov]
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hhalf : nMov = nMov / 2 + nMov / 2 := by
    obtain ⟨k, hk⟩ := heven
    omega
  have hMtr : M.trace = - (nFix : K) := by
    calc
      M.trace = ∑ i : S, -(if σ i = i then (1 : K) else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        change (if i = σ i then (-1 : K) else 0) = -(if σ i = i then 1 else 0)
        by_cases h : σ i = i <;> simp [h, Ne.symm]
      _ = - (nFix : K) := by rw [Finset.sum_neg_distrib, Finset.sum_boole]
  have h1tr : (1 : Matrix S S K).trace = (nFix : K) + (nMov : K) := by
    rw [Matrix.trace_one, ← hcard, Nat.cast_add]
  have hmovCast : (nMov : K) = 2 * ((nMov / 2 : ℕ) : K) := by
    exact_mod_cast (show nMov = 2 * (nMov / 2) by omega)
  have hPalt_tr : Palt.trace = ((nFix + nMov / 2 : ℕ) : K) := by
    dsimp [Palt]
    rw [Matrix.trace_smul, Matrix.trace_sub, h1tr, hMtr, hmovCast, Nat.cast_add, smul_eq_mul]
    field_simp
    ring
  have hPsym_tr : Psym.trace = ((nMov / 2 : ℕ) : K) := by
    dsimp [Psym]
    rw [Matrix.trace_smul, Matrix.trace_add, h1tr, hMtr, hmovCast, smul_eq_mul]
    field_simp
    ring
  have hiff2 : nMov / 2 = 0 ↔ ∀ i : S, σ i = i := by
    have hzero : nMov = 0 ↔ ∀ i : S, σ i = i := by
      simp [nMov, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact (show nMov / 2 = 0 ↔ nMov = 0 by omega).trans hzero
  have hiff1 : Psym = 0 ↔ ∀ i : S, σ i = i := by
    constructor
    · intro h
      rw [h, Matrix.trace_zero] at hPsym_tr
      exact hiff2.mp (Nat.cast_eq_zero.mp hPsym_tr.symm)
    · intro h
      have hM : M = -1 := by
        ext i j
        by_cases hij : i = j <;> simp [M, signedPermMat, h, hij, Ne.symm]
      simp [Psym, hM]
  exact ⟨hMM, hPalt2, hPsym2, hPaltPsym, hPsymPalt, hsum, heven, hPalt_tr, hPsym_tr,
    by omega, hiff1, hiff2⟩

private lemma part3 {K : Type*} [Field K] [CharZero K] (n : ℕ) (hn : 2 ≤ n) :
    (∀ X Y Z : Matrix (Fin n) (Fin n) K,
      isTraceless (slBracket X Y) ∧
      isTraceless (slJordan X Y) ∧
      slBracket Y X = -slBracket X Y ∧
      slJordan Y X = slJordan X Y ∧
      slBracket Z (slBracket X Y) = slBracket (slBracket Z X) Y + slBracket X (slBracket Z Y) ∧
      slBracket Z (slJordan X Y) = slJordan (slBracket Z X) Y + slJordan X (slBracket Z Y) ∧
      (slBracket X Y * Z).trace = -(Y * slBracket X Z).trace ∧
      (isTraceless Y → isTraceless Z → (slJordan X Y * Z).trace = (Y * slJordan X Z).trace)) ∧
    (∃ X Y : Matrix (Fin n) (Fin n) K,
      isTraceless X ∧ isTraceless Y ∧ slBracket X Y ≠ 0) ∧
    (∀ X Y : Matrix (Fin 2) (Fin 2) K,
      isTraceless X → isTraceless Y → slJordan X Y = 0) ∧
    (3 ≤ n → ∃ X : Matrix (Fin n) (Fin n) K,
      isTraceless X ∧ slJordan X X ≠ 0) := by
  have hn_ne : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X Y Z
    have hcycle : (X * Y * Z).trace = (Y * Z * X).trace :=
      (Matrix.trace_mul_cycle Y Z X).symm
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold isTraceless slBracket
      rw [Matrix.trace_sub, Matrix.trace_mul_comm X Y, sub_self]
    · unfold isTraceless slJordan
      rw [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.trace_one, Fintype.card_fin, Matrix.trace_mul_comm Y X]
      simp only [smul_eq_mul]
      field_simp [hn_ne] <;> ring
    · unfold slBracket
      abel
    · unfold slJordan
      rw [Matrix.trace_mul_comm Y X, add_comm (Y * X) (X * Y)]
    · unfold slBracket
      noncomm_ring
    · have htr : ((slBracket Z X) * Y).trace + (X * slBracket Z Y).trace = 0 := by
        simp only [slBracket, sub_mul, mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc,
          Matrix.trace_mul_cycle X Y Z]
        ring
      have hleft : slBracket Z (slJordan X Y) = slBracket Z (X * Y + Y * X) := by
        simp only [slBracket, slJordan, smul_smul, mul_sub, sub_mul, Matrix.mul_smul,
          Matrix.smul_mul, mul_one, one_mul]
        abel
      let U := slBracket Z X
      let W := slBracket Z Y
      have hmain : slBracket Z (X * Y + Y * X) = (U * Y + Y * U) + (X * W + W * X) := by
        dsimp [U, W, slBracket]
        noncomm_ring
      rw [hleft, hmain]
      change _ = slJordan U Y + slJordan X W
      unfold slJordan
      have hcorr :
          (2 / (n : K)) • (U * Y).trace • (1 : Matrix (Fin n) (Fin n) K) +
          (2 / (n : K)) • (X * W).trace • (1 : Matrix (Fin n) (Fin n) K) = 0 := by
        rw [← smul_add, ← add_smul, htr, zero_smul, smul_zero]
      rw [show (U * Y + Y * U - (2 / (n : K)) • (U * Y).trace • 1) +
          (X * W + W * X - (2 / (n : K)) • (X * W).trace • 1) =
          (U * Y + Y * U) + (X * W + W * X) -
          ((2 / (n : K)) • (U * Y).trace • 1 + (2 / (n : K)) • (X * W).trace • 1) by abel,
        hcorr, sub_zero]
    · simp only [slBracket, sub_mul, mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc, hcycle]
      ring
    · intro hY hZ
      change Y.trace = 0 at hY
      change Z.trace = 0 at hZ
      simp only [slJordan, sub_mul, add_mul, mul_sub, mul_add, Matrix.trace_sub,
        Matrix.trace_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
        Matrix.trace_smul, hY, hZ, smul_zero, sub_zero, ← Matrix.mul_assoc, hcycle]
      rw [add_comm]
  · let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have hij : i ≠ j := by
      intro h
      simpa [i, j] using congrArg Fin.val h
    refine ⟨Matrix.single i j (1 : K), Matrix.single j i 1, ?_, ?_, ?_⟩
    · simp [isTraceless, Matrix.trace_single_eq_of_ne, hij]
    · simp [isTraceless, Matrix.trace_single_eq_of_ne, hij.symm]
    · intro h
      have hentry := congrArg (fun A : Matrix (Fin n) (Fin n) K => A i i) h
      simp [slBracket, hij.symm] at hentry
  · intro X Y hX hY
    simp only [isTraceless, Matrix.trace, Matrix.diag, Fin.sum_univ_two] at hX hY
    have hX11 : X 1 1 = -X 0 0 := eq_neg_of_add_eq_zero_right hX
    have hY11 : Y 1 1 = -Y 0 0 := eq_neg_of_add_eq_zero_right hY
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [slJordan, Matrix.one_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Fin.sum_univ_two, smul_eq_mul, hX11, hY11] <;> ring
  · intro hn3
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    let k : Fin n := ⟨2, by omega⟩
    have hij : i ≠ j := by
      intro h
      simpa [i, j] using congrArg Fin.val h
    have hik : i ≠ k := by
      intro h
      simpa [i, k] using congrArg Fin.val h
    have hjk : j ≠ k := by
      intro h
      simpa [j, k] using congrArg Fin.val h
    let X : Matrix (Fin n) (Fin n) K := Matrix.single i j 1 + Matrix.single j i 1
    have hXX : X * X = Matrix.single i i 1 + Matrix.single j j 1 := by
      simp [X, add_mul, mul_add, hij, hij.symm, add_comm]
    have htr : (X * X).trace = (2 : K) := by
      rw [hXX, Matrix.trace_add, Matrix.trace_single_eq_same, Matrix.trace_single_eq_same]
      norm_num
    have hentry : (X * X) k k = 0 := by
      simp [hXX, hik, hjk]
    refine ⟨X, ?_, ?_⟩
    · simp [isTraceless, X, Matrix.trace_add, Matrix.trace_single_eq_of_ne, hij, Ne.symm hij]
    · intro h
      have hk := congrArg (fun A : Matrix (Fin n) (Fin n) K => A k k) h
      have hnonzero : (2 : K) / (n : K) * 2 ≠ 0 :=
        mul_ne_zero (div_ne_zero (by norm_num) hn_ne) (by norm_num)
      apply hnonzero
      simpa [slJordan, hentry, htr, smul_eq_mul] using hk

end OMA.S_mo_108732_sol

theorem OMA.solution : type_of% @OMA.S_mo_108732.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K A L _ _ _ _ _ _ τ ρ hττ hτmul hτρ
    exact OMA.S_mo_108732_sol.part1 τ ρ hττ hτmul hτρ
  · intro K S _ _ _ _ σ hσσ
    exact OMA.S_mo_108732_sol.part2 σ hσσ
  · intro K _ _ n hn
    exact OMA.S_mo_108732_sol.part3 n hn
