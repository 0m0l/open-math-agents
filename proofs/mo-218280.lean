import OMAStatements.S_mo_218280

open OMA.S_mo_218280

theorem OMA.solution : type_of% @OMA.S_mo_218280.main := by
  intro ρ
  have hlen : ∀ l : List DyckStep, l.length = l.count DyckStep.U + l.count DyckStep.D := fun l => by
    induction l with
    | nil => simp
    | cons x _ ih => cases x <;> simp [ih] <;> omega
  have hfin : ∀ n : ℕ, Set.Finite {w : DyckWord | w.semilength = n} := fun n => by
    refine Set.finite_coe_iff.mp <| Finite.of_injective
      (fun w : {w : DyckWord // w.semilength = n} =>
        fun i : Fin (2 * n) => decide (w.1.toList[i.1]? = some DyckStep.U)) ?_
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    have hla : a.toList.length = 2 * n := by
      have := hlen a.toList; have := a.count_U_eq_count_D; change a.toList.count DyckStep.U = n at ha; omega
    have hlb : b.toList.length = 2 * n := by
      have := hlen b.toList; have := b.count_U_eq_count_D; change b.toList.count DyckStep.U = n at hb; omega
    apply Subtype.ext
    have hl : a.toList = b.toList := List.ext_getElem (hla.trans hlb.symm) fun i hi hi' => by
      have h0 := congr_fun h ⟨i, hla ▸ hi⟩
      dsimp only at h0
      rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'] at h0
      cases ha' : a.toList[i] <;> cases hb' : b.toList[i] <;> simp_all
    cases a; cases b; cases hl; rfl
  let DSet (n : ℕ) : Set ℕ :=
    (fun p : DyckWord × DyckWord => ρ.dist p.1 p.2) ''
      ({u : DyckWord | u.semilength = n} ×ˢ {v : DyckWord | v.semilength = n})
  let diam (n : ℕ) : ℕ := sSup (DSet n)
  have hdiam : ∀ {u v : DyckWord}, u.semilength = v.semilength → ρ.dist u v ≤ diam u.semilength :=
    fun {u v} h => le_csSup (((hfin _).prod (hfin _)).image _).bddAbove ⟨(u, v), ⟨rfl, h.symm⟩, rfl⟩
  let A (w : DyckWord) : ℝ :=
    ((diam w.semilength : ℝ) + 1) / 2 + 1 / (4 * ((depth w : ℝ) + 1))
  let d (x y : DyckWord) : ℝ :=
    if x.semilength = y.semilength then (ρ.dist x y : ℝ) else A x + A y
  have hAgt : ∀ w, (diam w.semilength : ℝ) / 2 < A w := fun w => by
    have : (0 : ℝ) < 1 / (4 * ((depth w : ℝ) + 1)) := by positivity
    dsimp [A]; linarith
  have hApos : ∀ w, 0 < A w := fun w => by
    have : (0 : ℝ) ≤ diam w.semilength := Nat.cast_nonneg _
    linarith [hAgt w]
  have hstep : ∀ {u v : DyckWord}, u.semilength = v.semilength → A u ≤ (ρ.dist u v : ℝ) + A v := by
    intro u v huv
    by_cases h : u = v
    · subst h; simp [ρ.self]
    · have h1 : (1 : ℝ) ≤ ρ.dist u v := by exact_mod_cast Nat.pos_of_ne_zero fun h0 => h (ρ.eq_of_zero u v huv h0)
      have hu : (1 : ℝ) / (4 * ((depth u : ℝ) + 1)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; have : (0 : ℝ) ≤ depth u := Nat.cast_nonneg _; nlinarith
      have hv : (0 : ℝ) < 1 / (4 * ((depth v : ℝ) + 1)) := by positivity
      dsimp [A]; rw [huv]; linarith
  have hdepth : ∀ x y z, x.semilength ≠ y.semilength → y.semilength = z.semilength →
      depth z < depth y → d x y < d x z := by
    intro x y z hxy hyz hlt
    have hxz : x.semilength ≠ z.semilength := fun h => hxy (h.trans hyz.symm)
    dsimp [d]; rw [if_neg hxy, if_neg hxz]; dsimp [A]; rw [hyz]
    have hden : 4 * ((depth z : ℝ) + 1) < 4 * ((depth y : ℝ) + 1) := by
      have : (depth z : ℝ) < depth y := by exact_mod_cast hlt
      linarith
    linarith [one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < 4 * ((depth z : ℝ) + 1)) hden]
  refine ⟨d, fun x y => ?_, fun x y => ?_, fun x y => ?_, fun x y z => ?_,
    fun x y h => if_pos h, hdepth, hdepth _ _ _ (by decide) (by decide) (by decide)⟩
  · dsimp [d]; split_ifs
    · exact Nat.cast_nonneg _
    · linarith [hApos x, hApos y]
  · dsimp [d]; split_ifs with h
    · exact ⟨fun h0 => ρ.eq_of_zero x y h (by exact_mod_cast h0), fun h0 => by subst h0; simp [ρ.self]⟩
    · exact ⟨fun h0 => by linarith [hApos x, hApos y], fun h0 => absurd (congrArg _ h0) h⟩
  · dsimp [d]; split_ifs with h1 h2 h2
    · rw [ρ.symm x y h1]
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · ring
  · dsimp [d]
    by_cases hxz : x.semilength = z.semilength
    · rw [if_pos hxz]
      by_cases hxy : x.semilength = y.semilength
      · rw [if_pos hxy, if_pos (hxy.symm.trans hxz)]
        exact_mod_cast ρ.triangle x y z hxy (hxy.symm.trans hxz)
      · rw [if_neg hxy, if_neg fun h => hxy (hxz.trans h.symm)]
        have hbd : (ρ.dist x z : ℝ) ≤ diam x.semilength := by exact_mod_cast hdiam hxz
        have hAz := hAgt z; rw [← hxz] at hAz; linarith [hAgt x, hApos y]
    · rw [if_neg hxz]
      by_cases hxy : x.semilength = y.semilength
      · rw [if_pos hxy, if_neg fun h => hxz (hxy.trans h)]; linarith [hstep hxy]
      · by_cases hyz : y.semilength = z.semilength
        · rw [if_neg hxy, if_pos hyz]; have := hstep hyz.symm; rw [ρ.symm z y hyz.symm] at this; linarith
        · rw [if_neg hxy, if_neg hyz]; linarith [hApos y]
