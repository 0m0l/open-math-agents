import OMAStatements.S_mo_146864

-- Problem: "Contraction mapping principle" (https://mathoverflow.net/questions/146864)
-- Credit: Brandon Bodily (@brandonbodily · https://www.linkedin.com/in/brandon-bodily)
-- Banach-style argument for a separating, sequentially complete family of pseudometrics.

open OMA.S_mo_146864 in
theorem OMA.solution : type_of% @OMA.S_mo_146864.main := by
  intro X A hX d hpm hsep hcomp f hfc hcon
  have hsymm : ∀ α x y, d α x y = d α y x := fun α x y => (hpm α).2.1 x y
  have htri : ∀ α x y z, d α x z ≤ d α x y + d α y z := fun α x y z => (hpm α).2.2 x y z
  have hnn : ∀ α x y, 0 ≤ d α x y := by
    intro α x y
    have h := htri α x y x
    rw [(hpm α).1 x, hsymm α y x] at h
    linarith
  obtain ⟨u, hus⟩ : ∃ u : ℕ → X, ∀ n, u (n + 1) = f (u n) :=
    ⟨fun n => f^[n] hX.some, fun n => Function.iterate_succ_apply' f n hX.some⟩
  -- the orbit is Cauchy for every `d α`
  have hcau : FamCauchySeq d u := by
    intro α ε hε
    obtain ⟨γ, c, hc, hcα⟩ := hcon α
    obtain ⟨b, hb⟩ : ∃ b : ℕ → ℝ, ∀ n, b n = d γ (u n) (u (n + 1)) := ⟨_, fun n => rfl⟩
    have hstep : ∀ n, c * d α (u n) (u (n + 1)) ≤ b n - b (n + 1) := by
      intro n
      have h1 := hcα (u n) (u (n + 1))
      rw [← hus, ← hus] at h1
      rw [hb, hb]
      linarith
    have hbnn : ∀ n, 0 ≤ b n := fun n => by rw [hb]; exact hnn _ _ _
    have hmain : ∀ N n, N ≤ n → c * d α (u N) (u n) ≤ b N - b n := by
      intro N n hNn
      induction n, hNn using Nat.le_induction with
      | base => rw [(hpm α).1 (u N)]; simp
      | succ n hn ih =>
        have h1 := mul_le_mul_of_nonneg_left (htri α (u N) (u n) (u (n + 1))) hc.le
        have h2 := hstep n
        rw [mul_add] at h1
        linarith
    have hbdd : BddBelow (Set.range b) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hbnn n⟩
    have hε' : 0 < c * (ε / 2) := by positivity
    obtain ⟨N, hN⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ n, b n) hε')
    have hclose : ∀ m, N ≤ m → d α (u N) (u m) < ε / 2 := by
      intro m hm
      have h1 := hmain N m hm
      have h2 : (⨅ n, b n) ≤ b m := ciInf_le hbdd m
      have h3 : c * d α (u N) (u m) < c * (ε / 2) := by linarith
      exact lt_of_mul_lt_mul_left h3 hc.le
    refine ⟨N, fun m hm n hn => ?_⟩
    have h1 := htri α (u m) (u N) (u n)
    rw [hsymm α (u m) (u N)] at h1
    have h2 := hclose m hm
    have h3 := hclose n hn
    linarith
  obtain ⟨xs, hxs⟩ := hcomp u hcau
  -- by continuity, `u (n + 1) = f (u n) → f xs`
  have hfconv : ∀ α, ∀ ε > 0, ∃ N, ∀ n ≥ N, d α (u (n + 1)) (f xs) < ε := by
    intro α ε hε
    obtain ⟨F, δ, hδ, hFδ⟩ := hfc xs α ε hε
    have h := fun β => hxs β δ hδ
    choose M hM using h
    refine ⟨F.sup M, fun n hn => ?_⟩
    rw [hus, hsymm α (f (u n)) (f xs)]
    apply hFδ
    intro β hβ
    rw [hsymm β xs (u n)]
    exact hM β n (le_trans (Finset.le_sup hβ) hn)
  -- limits are unique, so `f xs = xs`
  have hfix : f xs = xs := by
    by_contra hne
    obtain ⟨α, hα⟩ := hsep _ _ hne
    have hpos : 0 < d α (f xs) xs := lt_of_le_of_ne (hnn _ _ _) (Ne.symm hα)
    obtain ⟨N1, hN1⟩ := hxs α _ (half_pos hpos)
    obtain ⟨N2, hN2⟩ := hfconv α _ (half_pos hpos)
    have h1 := hN1 (max N1 N2 + 1) (by omega)
    have h2 := hN2 (max N1 N2) (le_max_right _ _)
    have h3 := htri α (f xs) (u (max N1 N2 + 1)) xs
    rw [hsymm α (f xs) (u (max N1 N2 + 1))] at h3
    linarith
  -- uniqueness
  refine ⟨xs, hfix, fun y hy => ?_⟩
  by_contra hne
  obtain ⟨α, hα⟩ := hsep _ _ hne
  obtain ⟨γ, c, hc, hcα⟩ := hcon α
  have h1 := hcα y xs
  rw [hy, hfix] at h1
  have h3 : d α y xs ≤ 0 := by
    by_contra h
    have := mul_pos hc (not_le.mp h)
    linarith
  exact hα (le_antisymm h3 (hnn _ _ _))
