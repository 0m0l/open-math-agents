import OMAStatements.S_mo_294690

open OMA.S_mo_294690

theorem OMA.solution : type_of% @OMA.S_mo_294690.main := by
  classical
  intro R _ I hI hfg
  constructor
  · rintro ⟨J, hJ, huniq⟩
    have hc : IsCompactElement I := (Submodule.fg_iff_compact I).mp hfg
    have hbelow (K : Ideal R) (hK : ¬ I ≤ K) : K ≤ J := by
      obtain ⟨M, hKM, hM⟩ :=
        zorn_le_nonempty₀ {L : Ideal R | ¬ I ≤ L} (by
          intro C hC hchain L hL
          refine ⟨sSup C, ?_, fun Z hZ => le_sSup hZ⟩
          intro hsup
          obtain ⟨Z, hZ, hIZ⟩ := hc C (sSup C) ⟨L, hL⟩
            hchain.directedOn (isLUB_sSup C) hsup
          exact hC hZ hIZ) K hK
      exact (huniq M hM) ▸ hKM
    have hex : ∃ y : R, y ∈ I ∧ y ∉ J := by
      by_contra! hn
      exact hJ.1 hn
    obtain ⟨y, hyI, hyJ⟩ := hex
    have heq : I = Ideal.span {y} := by
      refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem I).mpr hyI)
      by_contra hn
      exact hyJ (hbelow _ hn (Ideal.mem_span_singleton_self y))
    refine ⟨y, heq, ?_⟩
    intro a b hab
    by_contra! hn
    have hmem (x : R) (hx : ¬ x ∣ y) : x ∈ J := by
      have hnot : ¬ I ≤ Ideal.span {x} := by
        intro hle
        exact hx (Ideal.mem_span_singleton.mp (hle hyI))
      exact hbelow _ hnot (Ideal.mem_span_singleton_self x)
    exact hyJ ((Ideal.span_singleton_le_iff_mem J).mpr
      (J.add_mem (hmem a hn.1) (hmem b hn.2)) (Ideal.mem_span_singleton.mpr hab))
  · rintro ⟨y, rfl, hadd⟩
    have hy : y ≠ 0 := by
      intro he
      apply hI
      simp [he]
    let J : Ideal R :=
      { carrier := {x | ¬ x ∣ y}
        zero_mem' := by simpa using hy
        add_mem' := by
          intro a b ha hb hab
          exact (hadd a b hab).elim ha hb
        smul_mem' := by
          intro a b hb hab
          exact hb ((dvd_mul_left b a).trans hab) }
    have hJ : ¬ Ideal.span {y} ≤ J := by
      intro hle
      have hm : y ∈ J := hle (Ideal.mem_span_singleton_self y)
      exact hm (dvd_refl y)
    have hbelow (K : Ideal R) (hK : ¬ Ideal.span {y} ≤ K) : K ≤ J := by
      intro x hx
      change ¬ x ∣ y
      intro hd
      exact hK (((Ideal.span_singleton_le_iff_mem K).mpr
        (((Ideal.span_singleton_le_iff_mem K).mpr hx) (Ideal.mem_span_singleton.mpr hd))))
    refine ⟨J, ⟨hJ, fun K hK _ => hbelow K hK⟩, ?_⟩
    intro K hK
    exact le_antisymm (hbelow K hK.1) (hK.2 hJ (hbelow K hK.1))
