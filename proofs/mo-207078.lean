import OMAStatements.S_mo_207078

open OMA.S_mo_207078

theorem OMA.solution : type_of% @OMA.S_mo_207078.main := by
  classical
  intro V _ _ _ k c hc Q T hcomm hQ hnil H hpol hflat hdeck
  let A := H Complex.I
  have hi : 0 < Complex.I.im := by simp
  have hi' : 0 < (Complex.I + 1).im := by simp
  obtain ⟨hint, hconj, hort, hsym, hpos⟩ := hpol Complex.I hi
  change DirectSum.IsInternal A at hint
  change ∀ p, ∀ v ∈ A p, c v ∈ A (k - p) at hconj
  change ∀ p, ∀ u ∈ A p, u ≠ 0 →
    0 < (Complex.I ^ (2 * p - k) * Q u (c u)).re at hpos
  have hfil (p : ℤ) : A p ≤ Fil A p :=
    le_iSup₂ (f := fun a (_ : a ∈ Set.Ici p) => A a) p (Set.mem_Ici.mpr le_rfl)
  have hTfil (p : ℤ) (v : V) (hv : v ∈ Fil A p) : T v ∈ Fil A p := by
    have eq : Fil A p = (Fil A p).map (T : V →ₗ[ℂ] V) :=
      (hflat Complex.I (Complex.I + 1) hi hi' p).trans (hdeck Complex.I hi p)
    rw [eq]
    exact Submodule.mem_map_of_mem hv
  let L (p : ℤ) : Submodule ℂ V := ⨆ a ∈ Set.Iic p, A a
  let U (p : ℤ) : Submodule ℂ V := ⨆ a ∈ Set.Ioi p, A a
  have hlow (p : ℤ) : A p ≤ L p :=
    le_iSup₂ (f := fun a (_ : a ∈ Set.Iic p) => A a) p (Set.mem_Iic.mpr le_rfl)
  have hcfil (p : ℤ) (v : V) (hv : v ∈ Fil A (k - p)) : c v ∈ L p := by
    have hle : Fil A (k - p) ≤ (L p).comap c := by
      unfold Fil
      refine iSup_le fun a => iSup_le fun ha => ?_
      intro x hx
      apply Submodule.mem_comap.mpr
      have ha' : k - p ≤ a := Set.mem_Ici.mp ha
      exact (le_iSup₂ (f := fun a (_ : a ∈ Set.Iic p) => A a) (k - a) (Set.mem_Iic.mpr (by omega)))
        (hconj a x hx)
    exact Submodule.mem_comap.mp (hle hv)
  have hsplit (p : ℤ) : Fil A p = A p ⊔ U p := by
    apply le_antisymm
    · unfold Fil
      refine iSup_le fun a => iSup_le fun ha => ?_
      have ha' : p ≤ a := Set.mem_Ici.mp ha
      rcases eq_or_lt_of_le ha' with he | hl
      · subst a
        exact le_sup_left
      · exact (le_iSup₂ (f := fun a (_ : a ∈ Set.Ioi p) => A a) a (Set.mem_Ioi.mpr hl)).trans le_sup_right
    · refine sup_le (hfil p) ?_
      change (⨆ a ∈ Set.Ioi p, A a) ≤ Fil A p
      refine iSup_le fun a => iSup_le fun ha => ?_
      exact le_iSup₂ (f := fun a (_ : a ∈ Set.Ici p) => A a) a (Set.mem_Ici.mpr (le_of_lt (Set.mem_Ioi.mp ha)))
  have hinter (p : ℤ) (x : V) (hx : x ∈ Fil A p) (hy : x ∈ L p) : x ∈ A p := by
    rw [hsplit] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    have hd : Disjoint (U p) (L p) := by
      apply hint.submodule_iSupIndep.disjoint_biSup_biSup
      rw [Set.disjoint_left]
      intro j hj hj'
      exact (not_lt_of_ge (Set.mem_Iic.mp hj')) (Set.mem_Ioi.mp hj)
    have hb' : b ∈ L p := by
      have hh := (L p).sub_mem hy (hlow p ha)
      simpa using hh
    have hz := Submodule.disjoint_def.mp hd b hb hb'
    simpa [hz] using ha
  have hTA (p : ℤ) (v : V) (hv : v ∈ A p) : T v ∈ A p := by
    apply hinter p
    · exact hTfil p v (hfil p hv)
    · have hcv := hTfil (k - p) (c v) (hfil (k - p) (hconj p v hv))
      rw [hcomm] at hcv
      simpa only [hc] using hcfil p (c (T v)) hcv
  let N : Module.End ℂ V := (T : V →ₗ[ℂ] V) - LinearMap.id
  have hN (v : V) : N v = T v - v := rfl
  have hNA (p : ℤ) (v : V) (hv : v ∈ A p) : N v ∈ A p := by
    rw [hN]
    exact (A p).sub_mem (hTA p v hv) hv
  have hstep (p : ℤ) (v : V) (hv : v ∈ A p) (hh : N (N v) = 0) : N v = 0 := by
    have hfixed : T (N v) = N v := sub_eq_zero.mp ((hN (N v)).symm.trans hh)
    have hsum : T v = v + N v := by rw [hN]; abel
    have he := hQ v (c (N v))
    rw [hcomm, hfixed, hsum, map_add, LinearMap.add_apply] at he
    have hz : Q (N v) (c (N v)) = 0 := by
      exact add_left_cancel (he.trans (add_zero _).symm)
    by_contra hn
    have hp := hpos p (N v) (hNA p v hv) hn
    simp [hz] at hp
  have hpow (n : ℕ) (p : ℤ) (v : V) (hv : v ∈ A p) (hh : (N ^ n) v = 0) : N v = 0 := by
    induction n generalizing v with
    | zero =>
      have hzero : v = 0 := by simpa using hh
      simp [hzero]
    | succ n ih =>
      rw [pow_succ, Module.End.mul_apply] at hh
      exact hstep p v hv (ih (N v) (hNA p v hv) hh)
  obtain ⟨n, hn⟩ := hnil
  change N ^ n = 0 at hn
  have hfix (p : ℤ) (v : V) (hv : v ∈ A p) : T v = v := by
    have hzero : (N ^ n) v = 0 := by simp [hn]
    exact sub_eq_zero.mp ((hN v).symm.trans (hpow n p v hv hzero))
  intro v
  have hv : v ∈ ⨆ p, A p := by rw [hint.submodule_iSup_eq_top]; trivial
  exact Submodule.iSup_induction A (motive := fun x => T x = x) hv hfix
    (map_zero T) (fun x y hx hy => by rw [map_add, hx, hy])
