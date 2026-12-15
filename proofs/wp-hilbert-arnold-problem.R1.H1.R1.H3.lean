import OMAReductions.R_wp_hilbert_arnold_problem_R1_H1_R1

namespace HilbertArnoldRolleQ32
open Set

theorem rolle_chain (m : ℕ) : ∀ (l u : ℝ) (g : ℝ → ℝ), ContDiffOn ℝ m g (Ioo l u) →
    ∀ t : Fin (m + 1) → ℝ, StrictMono t → (∀ i, t i ∈ Ioo l u) → (∀ i, g (t i) = 0) →
    ∃ s ∈ Ioo l u, iteratedDeriv m g s = 0 := by
  induction m with
  | zero =>
    intro l u g _ t _ ht hz
    exact ⟨t 0, ht 0, by simpa using hz 0⟩
  | succ m ih =>
    intro l u g hg t hmono ht hz
    have hsub : ∀ i : Fin (m + 1), Icc (t i.castSucc) (t i.succ) ⊆ Ioo l u := fun i x hx =>
      ⟨lt_of_lt_of_le (ht _).1 hx.1, lt_of_le_of_lt hx.2 (ht _).2⟩
    have hcont : ContinuousOn g (Ioo l u) := hg.continuousOn
    have hr : ∀ i : Fin (m + 1), ∃ c ∈ Ioo (t i.castSucc) (t i.succ), deriv g c = 0 := fun i =>
      exists_deriv_eq_zero (hmono Fin.castSucc_lt_succ) (hcont.mono (hsub i))
        (by rw [hz, hz])
    choose s hs hs0 using hr
    have hsmono : StrictMono s := by
      refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
      have h1 := (hs i.castSucc).2
      have h2 := (hs i.succ).1
      have : (i.castSucc).succ = (i.succ).castSucc := rfl
      rw [this] at h1
      exact h1.trans h2
    have hsin : ∀ i, s i ∈ Ioo l u := fun i => hsub i (Ioo_subset_Icc_self (hs i))
    have hg' : ContDiffOn ℝ m (deriv g) (Ioo l u) :=
      hg.deriv_of_isOpen isOpen_Ioo (by push_cast; exact le_rfl)
    obtain ⟨c, hc, hc0⟩ := ih l u (deriv g) hg' s hsmono hsin hs0
    exact ⟨c, hc, by rw [iteratedDeriv_succ']; exact hc0⟩

theorem H3 : ∀ (m : ℕ) (l u : ℝ) (g : ℝ → ℝ), ContDiffOn ℝ m g (Ioo l u) →
    (∀ t ∈ Ioo l u, iteratedDeriv m g t ≠ 0) → {t ∈ Ioo l u | g t = 0}.encard ≤ m := by
  intro m l u g hg hd
  by_contra hlt
  rw [not_le] at hlt
  have hle : ((m + 1 : ℕ) : ℕ∞) ≤ {t ∈ Ioo l u | g t = 0}.encard := by
    have := Order.add_one_le_of_lt hlt
    exact_mod_cast this
  obtain ⟨T, hTsub, hTcard⟩ := Set.exists_subset_encard_eq hle
  have hTfin : T.Finite := Set.finite_of_encard_eq_coe hTcard
  have hcard : hTfin.toFinset.card = m + 1 := by
    have := hTcard
    rw [← hTfin.coe_toFinset, Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this
  let f := hTfin.toFinset.orderEmbOfFin hcard
  have hfT : ∀ i, f i ∈ T := fun i => by
    exact hTfin.mem_toFinset.mp (hTfin.toFinset.orderEmbOfFin_mem hcard i)
  obtain ⟨c, hc, hc0⟩ := rolle_chain m l u g hg f f.strictMono (fun i => (hTsub (hfT i)).1)
    (fun i => (hTsub (hfT i)).2)
  exact hd c hc hc0

end HilbertArnoldRolleQ32

theorem OMA.solution : OMA.R_wp_hilbert_arnold_problem_R1_H1_R1.H3 :=
  HilbertArnoldRolleQ32.H3
