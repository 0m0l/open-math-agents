import OMAStatements.S_mo_235805

open OMA.S_mo_235805

private theorem skew (n : ℕ) (u v : Fin (2 * n) → ℂ) :
    stdHolSymp n v u = -stdHolSymp n u v := by
  change (∑ i : Fin n, _) = -(∑ i : Fin n, _)
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem nondeg (n : ℕ) (u : Fin (2 * n) → ℂ)
    (h : ∀ w, stdHolSymp n u w = 0) : u = 0 := by
  let ev (i : Fin n) : Fin (2 * n) := ⟨2 * i.val, by omega⟩
  let od (i : Fin n) : Fin (2 * n) := ⟨2 * i.val + 1, by omega⟩
  have heo (i j : Fin n) : ev i ≠ od j := by
    intro hh
    have hh' := congrArg Fin.val hh
    change 2 * i.val = 2 * j.val + 1 at hh'
    omega
  have hev {i j : Fin n} (hh : ev i = ev j) : i = j := by
    apply Fin.ext
    have hh' := congrArg Fin.val hh
    change 2 * i.val = 2 * j.val at hh'
    omega
  have hod {i j : Fin n} (hh : od i = od j) : i = j := by
    apply Fin.ext
    have hh' := congrArg Fin.val hh
    change 2 * i.val + 1 = 2 * j.val + 1 at hh'
    omega
  have hEven (j : Fin n) : u (ev j) = 0 := by
    let w (k : Fin (2 * n)) : ℂ := if k = od j then 1 else 0
    have hw := h w
    change (∑ i : Fin n, (u (ev i) * w (od i) - u (od i) * w (ev i))) = 0 at hw
    rw [Finset.sum_eq_single j] at hw
    · simpa [w, heo] using hw
    · intro i _ hij
      simp [w, heo, show od i ≠ od j from fun hh => hij (hod hh)]
    · simp
  have hOdd (j : Fin n) : u (od j) = 0 := by
    let w (k : Fin (2 * n)) : ℂ := if k = ev j then 1 else 0
    have hw := h w
    change (∑ i : Fin n, (u (ev i) * w (od i) - u (od i) * w (ev i))) = 0 at hw
    rw [Finset.sum_eq_single j] at hw
    · simpa [w, Ne.symm (heo j j)] using hw
    · intro i _ hij
      simp [w, Ne.symm (heo j i), show ev i ≠ ev j from fun hh => hij (hev hh)]
    · simp
  funext k
  let j : Fin n := ⟨k.val / 2, by omega⟩
  change u k = 0
  by_cases hk : k.val % 2 = 0
  · have hke : k = ev j := Fin.ext (by change k.val = 2 * (k.val / 2); omega)
    rw [hke, hEven]
  · have hko : k = od j := Fin.ext (by change k.val = 2 * (k.val / 2) + 1; omega)
    rw [hko, hOdd]

private theorem orth_dim (n : ℕ) (L : Submodule ℂ (Fin (2 * n) → ℂ)) :
    Module.finrank ℂ L + Module.finrank ℂ (sympOrth n L) = 2 * n := by
  let B := stdHolSymp n
  have hinj : Function.Injective B := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro v hv
    apply nondeg n v
    intro w
    exact LinearMap.congr_fun hv w
  have hsur : Function.Surjective B := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hinj, Subspace.dual_finrank_eq]
  let R := (B.flip.comp L.subtype).flip
  have hR : Function.Surjective R := by
    intro f
    obtain ⟨g, hg⟩ := LinearMap.exists_extend f
    obtain ⟨v, hv⟩ := hsur g
    refine ⟨v, LinearMap.ext fun u => ?_⟩
    change B v u = f u
    rw [hv]
    exact LinearMap.congr_fun hg u
  have hr := R.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hR, finrank_top] at hr
  change Module.finrank ℂ (Module.Dual ℂ L) + Module.finrank ℂ (sympOrth n L) =
    Module.finrank ℂ (Fin (2 * n) → ℂ) at hr
  simpa [Subspace.dual_finrank_eq] using hr

theorem OMA.solution : type_of% @OMA.S_mo_235805.main := by
  have hlag (n : ℕ) (L : Submodule ℂ (Fin (2 * n) → ℂ)) :
      L = sympOrth n L ↔ L ≤ sympOrth n L ∧ Module.finrank ℂ L = n := by
    have hd := orth_dim n L
    constructor
    · intro h
      refine ⟨h.le, ?_⟩
      rw [← h] at hd
      omega
    · rintro ⟨hle, hf⟩
      exact Submodule.eq_of_le_of_finrank_le hle (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n u v
    refine ⟨skew n u v, ?_, nondeg n u⟩
    change (∑ i : Fin n, _) = 0
    simp [mul_comm]
  · intro n L
    refine ⟨orth_dim n L, ?_, hlag n L⟩
    intro h
    have hm := Submodule.finrank_mono h
    have hd := orth_dim n L
    omega
  · intro n b π hsur hle hf
    have hd := π.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsur, finrank_top] at hd
    have hdim : Module.finrank ℂ (Fin b → ℂ) = b := by simp
    have hamb : Module.finrank ℂ (Fin (2 * n) → ℂ) = 2 * n := by simp
    exact ⟨hf, by omega, (hlag n _).2 ⟨hle, hf⟩⟩
  · intro a b c d e f M
    have hdet : M.det = (a * f - b * e + c * d) ^ 2 := by
      dsimp [M]
      simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,
        Matrix.of_apply, Fin.succAbove]
      <;> ring
    exact ⟨hdet, by rw [hdet]; simp⟩
