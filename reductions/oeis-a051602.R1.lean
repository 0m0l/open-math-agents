import OMAStatements.S_oeis_a051602

-- Credit: @para1lel
-- A bounded version of the grid reduction for planar square counts
-- (cf. Kurz, arXiv:2112.12716). Both coordinates use the same Freiman map.
namespace OMA.R_oeis_a051602_R1

open Classical OMA.S_oeis_a051602

/-- A bounded, order-preserving Freiman model for one finite set of reals.
One route is to normalize the minimum to zero and consecutive gaps to at least
one, take a vertex of the resulting polyhedron and clear determinants. The
pair-sum equations have coefficients of absolute value at most two. -/
def H1 : Prop :=
  ∀ (n : ℕ) (A : Finset ℝ), A.card ≤ 2 * n → ∃ f : ℝ → ℝ,
    StrictMonoOn f (A : Set ℝ) ∧
    (∀ x ∈ A, f x ∈ (Finset.range ((2 * n).factorial * 2 ^ (2 * n) + 1)).image
      (Nat.cast : ℕ → ℝ)) ∧
    ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d → f a + f b = f c + f d

/-- Density of sizes with a strict challenger from a prescribed finite grid.
Only the challenger ranges over this box. The competing disk can depend on it. -/
def H2 : Prop :=
  Filter.Tendsto (fun N : ℕ =>
    (((Finset.range N).filter (fun n =>
      let I := (Finset.range ((2 * n).factorial * 2 ^ (2 * n) + 1)).image (Nat.cast : ℕ → ℝ)
      ∃ T ∈ (I ×ˢ I).powersetCard n, ∀ S : Finset (ℝ × ℝ),
        S.card = n → IsCircleGrid S → numSquares S < numSquares T)).card : ℝ) / (N : ℝ))
    Filter.atTop (nhds 0)

/-- The two diagonals share a midpoint and are quarter-turns of each other. -/
lemma of_diagonals (a b c d : ℝ × ℝ) (hne : a ≠ c)
    (hx : a.1 + c.1 = b.1 + d.1) (hy : a.2 + c.2 = b.2 + d.2)
    (hu : d.1 + c.2 = b.1 + a.2) (hv : b.2 + c.1 = d.2 + a.1) :
    IsSquare {a, b, c, d} := by
  let o := ((a.1 + c.1) / 2, (a.2 + c.2) / 2)
  let v := ((a.1 - c.1) / 2, (a.2 - c.2) / 2)
  have hn : v ≠ (0, 0) := by
    intro h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact hne (Prod.ext (by linarith) (by linarith))
  have ha : (o.1 + v.1, o.2 + v.2) = a := Prod.ext (by dsimp [o, v]; ring) (by dsimp [o, v]; ring)
  have hb : (o.1 - v.2, o.2 + v.1) = b := Prod.ext (by dsimp [o, v]; linarith)
    (by dsimp [o, v]; linarith)
  have hc : (o.1 - v.1, o.2 - v.2) = c := Prod.ext (by dsimp [o, v]; ring) (by dsimp [o, v]; ring)
  have hd : (o.1 + v.2, o.2 - v.1) = d := Prod.ext (by dsimp [o, v]; linarith)
    (by dsimp [o, v]; linarith)
  exact ⟨o, v, hn, by rw [ha, hb, hc, hd]⟩

/-- Four linear identities suffice even when the centre and displacement
coordinates themselves do not belong to the domain of the Freiman model. -/
private lemma image_square {A : Finset ℝ} {f : ℝ → ℝ}
    (hadd : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d → f a + f b = f c + f d)
    {Q : Finset (ℝ × ℝ)} (hq : IsSquare Q) (hsub : Q ⊆ A ×ˢ A)
    (hinj : Set.InjOn (fun p : ℝ × ℝ => (f p.1, f p.2)) (Q : Set (ℝ × ℝ))) :
    IsSquare (Q.image fun p => (f p.1, f p.2)) := by
  obtain ⟨⟨x, y⟩, ⟨u, v⟩, hne, rfl⟩ := hq
  dsimp only at hsub hinj ⊢
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_product] at hsub
  obtain ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩, ⟨hc, hc'⟩, hd, hd'⟩ := hsub
  simp only [Finset.image_insert, Finset.image_singleton]
  apply of_diagonals
  · intro he
    have he' : (x + u, y + v) = (x - u, y - v) := hinj (by simp) (by simp) he
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj he'
    exact hne (Prod.ext (by dsimp; linarith) (by dsimp; linarith))
  · exact hadd _ ha _ hc _ hb _ hd (by ring)
  · exact hadd _ ha' _ hc' _ hb' _ hd' (by ring)
  · exact hadd _ hd _ hc' _ hb _ ha' (by ring)
  · exact hadd _ hb' _ hc _ hd' _ ha (by ring)

/-- Compress all coordinates simultaneously. An injection on vertices also
induces an injection on the collection of square subsets. -/
private lemma compress (model : H1) (n : ℕ) (T : Finset (ℝ × ℝ)) (ht : T.card = n) :
    let I := (Finset.range ((2 * n).factorial * 2 ^ (2 * n) + 1)).image (Nat.cast : ℕ → ℝ)
    ∃ U ∈ (I ×ˢ I).powersetCard n, numSquares T ≤ numSquares U := by
  intro I
  let A := T.image Prod.fst ∪ T.image Prod.snd
  have hA : A.card ≤ 2 * n := by
    rw [two_mul, ← ht]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  obtain ⟨f, hmon, him, hadd⟩ := model n A hA
  let F (p : ℝ × ℝ) := (f p.1, f p.2)
  have hT (p) (hp : p ∈ T) : p.1 ∈ A ∧ p.2 ∈ A :=
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)⟩
  have hinj : Set.InjOn F (T : Set (ℝ × ℝ)) := by
    intro p hp q hq he
    exact Prod.ext (hmon.injOn (hT p hp).1 (hT q hq).1 (congrArg Prod.fst he))
      (hmon.injOn (hT p hp).2 (hT q hq).2 (congrArg Prod.snd he))
  refine ⟨T.image F, Finset.mem_powersetCard.mpr ⟨?_, (Finset.card_image_iff.mpr hinj).trans ht⟩, ?_⟩
  · apply Finset.image_subset_iff.mpr
    exact fun p hp => Finset.mem_product.mpr ⟨him _ (hT p hp).1, him _ (hT p hp).2⟩
  · unfold numSquares
    apply Finset.card_le_card_of_injOn (Finset.image F)
    · intro Q hQ
      obtain ⟨hs, hsq⟩ := Finset.mem_filter.mp hQ
      have hQT := Finset.mem_powerset.mp hs
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.image_subset_image hQT), ?_⟩
      exact image_square hadd hsq (fun p hp => Finset.mem_product.mpr (hT p (hQT hp)))
        (hinj.mono (Finset.coe_subset.mpr hQT))
    · intro Q hQ R hR he
      have hQT := Finset.mem_powerset.mp (Finset.mem_filter.mp hQ).1
      have hRT := Finset.mem_powerset.mp (Finset.mem_filter.mp hR).1
      apply Finset.coe_injective
      apply (hinj.image_eq_image_iff (Finset.coe_subset.mpr hQT) (Finset.coe_subset.mpr hRT)).mp
      rw [← Finset.coe_image, ← Finset.coe_image, he]

/-- A single box competitor suffices to certify exceptionality, since the
box has a finite family of n-element subsets and hence a maximizer. -/
private lemma challenger (model : H1) (n : ℕ) (hbad : ¬ HasCircleGridMax n) :
    let I := (Finset.range ((2 * n).factorial * 2 ^ (2 * n) + 1)).image (Nat.cast : ℕ → ℝ)
    ∃ T ∈ (I ×ˢ I).powersetCard n, ∀ S : Finset (ℝ × ℝ),
      S.card = n → IsCircleGrid S → numSquares S < numSquares T := by
  intro I
  obtain ⟨P, hP⟩ := Infinite.exists_subset_card_eq (ℝ × ℝ) n
  obtain ⟨U, hU, _⟩ := compress model n P hP
  obtain ⟨T, hT, hmax⟩ := ((I ×ˢ I).powersetCard n).exists_max_image numSquares ⟨U, hU⟩
  refine ⟨T, hT, fun S hs hgrid => lt_of_not_ge fun hle => hbad ⟨S, hs, hgrid, ?_⟩⟩
  intro R hR
  obtain ⟨V, hV, hcount⟩ := compress model n R hR
  exact hcount.trans ((hmax V hV).trans hle)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a051602.main := by
  intro model h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
  · intro N
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · intro N
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro n hn
    obtain ⟨hN, hbad⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hN, challenger model n hbad⟩

end OMA.R_oeis_a051602_R1
