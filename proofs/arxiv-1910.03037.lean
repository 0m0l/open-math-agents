import OMAStatements.S_arxiv_1910_03037

namespace OMA.Aux

open PowerSeries

variable {k : Type*} [Field k]

noncomputable def sq (a : PowerSeries k) : ℕ → k
  | 0 => 1
  | 1 => coeff 1 a / 2
  | m + 2 => (coeff (m + 2) a -
      ∑ p ∈ (Finset.antidiagonal m).attach,
        have := Finset.mem_antidiagonal.mp p.2
        sq a (p.1.1 + 1) * sq a (p.1.2 + 1)) / 2
  decreasing_by all_goals omega

lemma sum_aux (f : ℕ → k) (m : ℕ) :
    ∑ p ∈ Finset.antidiagonal (m + 2), f p.1 * f p.2 =
      2 * f 0 * f (m + 2) + ∑ p ∈ Finset.antidiagonal m, f (p.1 + 1) * f (p.2 + 1) := by
  rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
  simp; ring

lemma exists_sqrt (a : PowerSeries k) (h2 : (2 : k) ≠ 0) (ha : constantCoeff a = 1) :
    ∃ g : PowerSeries k, g * g = a := by
  refine ⟨PowerSeries.mk (sq a), ?_⟩
  ext n
  rcases n with _ | _ | m
  · simp [sq, ha]
  · rw [coeff_mul, Finset.Nat.antidiagonal_succ]
    simp [sq]
    field_simp
    ring
  · rw [coeff_mul]
    simp only [coeff_mk]
    rw [sum_aux (sq a) m]
    have e : sq a (m + 2) = (coeff (m + 2) a -
        ∑ p ∈ Finset.antidiagonal m, sq a (p.1 + 1) * sq a (p.2 + 1)) / 2 := by
      rw [sq]
      congr 2
      exact Finset.sum_attach (Finset.antidiagonal m) (fun p => sq a (p.1 + 1) * sq a (p.2 + 1))
    rw [e, show sq a 0 = 1 by simp [sq]]
    field_simp
    ring

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_03037.main := by
  intro k _ _ hk
  have h2 : (2 : k) ≠ 0 := Ring.two_ne_zero hk
  have h1 : (powMonoidHom 2 : (PowerSeries k)ˣ →* (PowerSeries k)ˣ).range =
      (powMonoidHom 2 : kˣ →* kˣ).range.comap
        (Units.map ((PowerSeries.constantCoeff (R := k)).toMonoidHom)) := by
    ext u
    simp only [MonoidHom.mem_range, Subgroup.mem_comap, powMonoidHom_apply]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨Units.map ((PowerSeries.constantCoeff (R := k)).toMonoidHom) v, by simp⟩
    · rintro ⟨c, hc⟩
      have hc' : ((c : k)) ^ 2 = PowerSeries.constantCoeff (u : PowerSeries k) := by
        have := congrArg Units.val hc
        simpa using this
      obtain ⟨g, hg⟩ := OMA.Aux.exists_sqrt ((u : PowerSeries k) * PowerSeries.C ((c : k)⁻¹ ^ 2))
        h2 (by simp [← hc'])
      have key : (PowerSeries.C (c : k) * g) ^ 2 = (u : PowerSeries k) := by
        rw [mul_pow, sq g, hg, ← mul_assoc, mul_comm _ (u : PowerSeries k), mul_assoc,
          ← map_pow, ← map_mul]
        simp
      have hu : IsUnit (PowerSeries.C (c : k) * g) := by
        have : IsUnit ((PowerSeries.C (c : k) * g) ^ 2) := key ▸ u.isUnit
        exact (isUnit_pow_iff (by norm_num)).mp this
      refine ⟨hu.unit, ?_⟩
      ext
      simp [key]
  refine ⟨h1, ?_⟩
  rw [h1, Subgroup.index_comap_of_surjective]
  · rw [IsCyclic.index_powMonoidHom_range]
    haveI := Fintype.ofFinite k
    have hodd := FiniteField.odd_card_of_char_ne_two hk
    have hc := Nat.card_eq_card_units_add_one (α := k)
    rw [Nat.card_eq_fintype_card (α := k)] at hc
    have : 2 ∣ Nat.card kˣ := by omega
    exact Nat.gcd_eq_right this
  · intro c
    refine ⟨Units.map (PowerSeries.C (R := k)).toMonoidHom c, ?_⟩
    ext
    simp
