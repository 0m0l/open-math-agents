import OMAStatements.S_mo_461420
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_461420.Pf

theorem helper (V : Type*) [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    let d := metricTable G
    (∀ x y, d x y = 0 ↔ x = y) ∧
    (∀ x y, d x y = d y x) ∧
    (∀ x y z, d x z ≤ d x y + d y z) ∧
    (∀ k, doublesAtMost d ((Fintype.card V + 1) * k) ↔
      ∃ D : Finset V, D.card ≤ k ∧ dominates G D) := by
  intro d
  have hle2 : ∀ x y, d x y ≤ 2 := by
    intro x y; simp only [d, metricTable]; split_ifs <;> omega
  have h0 : ∀ x y, d x y = 0 ↔ x = y := by
    intro x y; simp only [d, metricTable]; split_ifs with h1 h2 <;> simp_all
  have hsym : ∀ x y, d x y = d y x := by
    intro x y; simp only [d, metricTable]
    by_cases h : x = y
    · subst h; rfl
    · have h' : y ≠ x := fun e => h e.symm
      rw [if_neg h, if_neg h']
      by_cases ha : x.1 = y.1 ∧ G.Adj x.2 y.2
      · rw [if_pos ha, if_pos ⟨ha.1.symm, ha.2.symm⟩]
      · rw [if_neg ha, if_neg (fun hb => ha ⟨hb.1.symm, hb.2.symm⟩)]
  have h1le : ∀ x y, x ≠ y → 1 ≤ d x y := by
    intro x y h; by_contra h'
    exact h ((h0 x y).mp (by omega))
  refine ⟨h0, hsym, ?_, ?_⟩
  · intro x y z
    by_cases hxz : x = z
    · subst hxz; rw [(h0 x x).mpr rfl]; omega
    by_cases hxy : x = y
    · subst hxy; rw [(h0 x x).mpr rfl]; omega
    by_cases hyz : y = z
    · subst hyz; rw [(h0 y y).mpr rfl]; omega
    have := h1le x y hxy; have := h1le y z hyz; have := hle2 x z; omega
  intro k
  constructor
  · intro hk
    obtain ⟨v0⟩ := (inferInstance : Nonempty V)
    obtain ⟨cs, hcard, hcov⟩ := hk (0, v0) 2 (by norm_num)
    have hp : cs.card ≤ (Finset.univ : Finset (Fin (Fintype.card V + 1))).card * k := by
      simpa using hcard
    obtain ⟨i, -, hi⟩ := Finset.exists_card_fiber_le_of_card_le_mul (f := Prod.fst)
      Finset.univ_nonempty hp
    refine ⟨({x ∈ cs | x.1 = i}).image Prod.snd, Finset.card_image_le.trans hi, ?_⟩
    intro v
    obtain ⟨y, hy, hyd⟩ := hcov (i, v) (by exact_mod_cast (hle2 _ _))
    have hyd' : d y (i, v) ≤ 1 := by norm_num at hyd; exact hyd
    simp only [d, metricTable] at hyd'
    by_cases he : y = (i, v)
    · subst he
      exact ⟨v, Finset.mem_image.mpr ⟨(i, v), by simp [hy], rfl⟩, Or.inl rfl⟩
    rw [if_neg he] at hyd'
    by_cases ha : y.1 = (i, v).1 ∧ G.Adj y.2 (i, v).2
    · exact ⟨y.2, Finset.mem_image.mpr ⟨y, by simp [hy, ha.1], rfl⟩, Or.inr ha.2⟩
    · rw [if_neg ha] at hyd'; omega
  · rintro ⟨D, hD, hdom⟩
    obtain ⟨v0⟩ := (inferInstance : Nonempty V)
    have hk1 : 1 ≤ k := by
      obtain ⟨y, hy, -⟩ := hdom v0
      have := Finset.card_pos.mpr ⟨y, hy⟩
      omega
    intro c r hr
    by_cases hr2 : r < 2
    · refine ⟨(Finset.univ : Finset V).image (fun v => (c.1, v)), ?_, ?_⟩
      · refine Finset.card_image_le.trans ?_
        simp only [Finset.card_univ]
        nlinarith
      · intro x hx
        refine ⟨x, ?_, ?_⟩
        · have hne : d c x ≠ 2 := by
            intro h; rw [h] at hx; norm_num at hx; linarith
          simp only [d, metricTable] at hne
          have hx1 : x.1 = c.1 := by
            by_cases he : c = x
            · rw [he]
            · rw [if_neg he] at hne
              by_cases ha : c.1 = x.1 ∧ G.Adj c.2 x.2
              · exact ha.1.symm
              · rw [if_neg ha] at hne; exact absurd rfl hne
          exact Finset.mem_image.mpr ⟨x.2, Finset.mem_univ _, by rw [← hx1]⟩
        · rw [(h0 x x).mpr rfl]; simp only [Nat.cast_zero]; linarith
    · refine ⟨Finset.univ ×ˢ D, ?_, ?_⟩
      · rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
        exact Nat.mul_le_mul_left _ hD
      · intro x _
        obtain ⟨v, hv, hvx⟩ := hdom x.2
        refine ⟨(x.1, v), Finset.mem_product.mpr ⟨Finset.mem_univ _, hv⟩, ?_⟩
        have : d (x.1, v) x ≤ 1 := by
          simp only [d, metricTable]
          rcases hvx with h | h
          · subst h; simp
          · split_ifs with h1 h2
            · omega
            · omega
            · exact absurd ⟨trivial, h⟩ h2
        have : (d (x.1, v) x : ℝ) ≤ 1 := by exact_mod_cast this
        linarith

end OMA.S_mo_461420.Pf

theorem OMA.solution : type_of% @OMA.S_mo_461420.main :=
  fun V _ _ _ G _ => OMA.S_mo_461420.Pf.helper V G
