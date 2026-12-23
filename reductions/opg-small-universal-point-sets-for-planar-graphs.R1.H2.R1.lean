import OMAReductions.R_opg_small_universal_point_sets_for_planar_graphs_R1

namespace OMA.R_opg_small_universal_point_sets_for_planar_graphs_R1_H2_R1

open SimpleGraph OMA.S_opg_small_universal_point_sets_for_planar_graphs

private theorem separate {a b c d : ℝ × ℝ} (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) (r : ℝ)
    (ha : f a ≤ r) (hb : f b ≤ r) (hs : f a < r ∨ f b < r)
    (hc : r ≤ f c) (hd : r ≤ f d) :
    Disjoint (openSegment ℝ a b) (openSegment ℝ c d) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨u,v,hu,hv,huv,rfl⟩ ⟨x,y,hx,hy,hxy,he⟩
  have eq := congrArg f he
  simp only [map_add, map_smul, smul_eq_mul] at eq
  have lo : r ≤ x * f c + y * f d := by
    calc
      r = x * r + y * r := by rw [← add_mul, hxy, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hc hx.le)
        (mul_le_mul_of_nonneg_left hd hy.le)
  have hi : u * f a + v * f b < r := by
    calc
      _ < u * r + v * r := by
        rcases hs with h | h
        · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h hu)
            (mul_le_mul_of_nonneg_left hb hv.le)
        · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left ha hu.le)
            (mul_lt_mul_of_pos_left h hv)
      _ = r := by rw [← add_mul, huv, one_mul]
  exact hi.not_ge (eq ▸ lo)

private theorem drawing {n : ℕ} {G M : SimpleGraph (Fin n)} (h : G ≤ M)
    {P : Finset (ℝ × ℝ)} (fit :
    ∃ p : Fin n → ℝ × ℝ, (∀ i, p i ∈ P) ∧
    ∀ a b c d, (a = b ∨ M.Adj a b) → (c = d ∨ M.Adj c d) → s(a,b) ≠ s(c,d) →
      ∃ (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) (r : ℝ),
        f (p a) ≤ r ∧ f (p b) ≤ r ∧ (f (p a) < r ∨ f (p b) < r) ∧
        r ≤ f (p c) ∧ r ≤ f (p d)) : HasStraightLineDrawingOn G P := by
  obtain ⟨p,hp,sep⟩ := fit
  have self (i : Fin n) : p i ∈ openSegment ℝ (p i) (p i) := by simp
  have dis (a b c d : Fin n) (hab : a = b ∨ M.Adj a b) (hcd : c = d ∨ M.Adj c d)
      (hne : s(a,b) ≠ s(c,d)) :
      Disjoint (openSegment ℝ (p a) (p b)) (openSegment ℝ (p c) (p d)) := by
    obtain ⟨f,r,ha,hb,hs,hc,hd⟩ := sep a b c d hab hcd hne
    exact separate f r ha hb hs hc hd
  refine ⟨p, ?_, hp, ?_, ?_⟩
  · intro i j e
    by_contra ne
    exact Set.disjoint_left.mp (dis i i j j (.inl rfl) (.inl rfl)
      (by simp [ne])) (self i) (e.symm ▸ self j)
  · intro u v huv w hw
    have ne : s(u,v) ≠ s(w,w) := by
      intro e
      rcases Sym2.eq_iff.mp e with h' | h' <;> exact huv.ne (h'.1.trans h'.2.symm)
    exact Set.disjoint_left.mp (dis u v w w (.inr (h huv)) (.inl rfl) ne) hw (self w)
  · exact fun u v x y huv hxy => dis u v x y (.inr (h huv)) (.inr (h hxy))

/-- Linear size point sets for maximal planar graphs without a cut triangle. -/
def H1 : Prop :=
  ∃ C N : ℕ, ∀ n ≥ N, ∃ P : Finset (ℝ × ℝ), P.card ≤ C * n ∧
    ∀ G : SimpleGraph (Fin n), Maximal IsPlanar G → ¬ (∃ T : Finset (Fin n), G.IsNClique 3 T ∧
    ¬ (G.induce (↑T : Set (Fin n))ᶜ).Preconnected) →
    ∃ p : Fin n → ℝ × ℝ, (∀ i, p i ∈ P) ∧
    ∀ a b c d, (a = b ∨ G.Adj a b) → (c = d ∨ G.Adj c d) → s(a,b) ≠ s(c,d) →
      ∃ (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) (r : ℝ),
        f (p a) ≤ r ∧ f (p b) ≤ r ∧ (f (p a) < r ∨ f (p b) < r) ∧
        r ≤ f (p c) ∧ r ≤ f (p d)

/-- Linear size point sets for maximal planar graphs with a cut triangle. -/
def H2 : Prop :=
  ∃ C N : ℕ, ∀ n ≥ N, ∃ P : Finset (ℝ × ℝ), P.card ≤ C * n ∧
    ∀ G : SimpleGraph (Fin n), Maximal IsPlanar G → (∃ T : Finset (Fin n), G.IsNClique 3 T ∧
    ¬ (G.induce (↑T : Set (Fin n))ᶜ).Preconnected) →
    ∃ p : Fin n → ℝ × ℝ, (∀ i, p i ∈ P) ∧
    ∀ a b c d, (a = b ∨ G.Adj a b) → (c = d ∨ G.Adj c d) → s(a,b) ≠ s(c,d) →
      ∃ (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) (r : ℝ),
        f (p a) ≤ r ∧ f (p b) ≤ r ∧ (f (p a) < r ∨ f (p b) < r) ∧
        r ≤ f (p c) ∧ r ≤ f (p d)

theorem main : H1 → H2 → OMA.R_opg_small_universal_point_sets_for_planar_graphs_R1.H2 := by
  classical
  rintro ⟨A,N,ha⟩ ⟨B,K,hb⟩
  refine ⟨A+B, max N K, fun n hn => ?_⟩
  obtain ⟨P,hP,p⟩ := ha n (le_trans (le_max_left _ _) hn)
  obtain ⟨Q,hQ,q⟩ := hb n (le_trans (le_max_right _ _) hn)
  refine ⟨P ∪ Q, ?_, ?_⟩
  · rw [add_mul]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hP hQ)
  intro G hg
  let S := {M : SimpleGraph (Fin n) | G ≤ M ∧ IsPlanar M}
  obtain ⟨M,⟨gm,hm⟩,maxM⟩ := S.toFinite.exists_maximal ⟨G, le_rfl, hg⟩
  have maximal : Maximal IsPlanar M :=
    ⟨hm, fun _ ht mt => maxM ⟨gm.trans mt,ht⟩ mt⟩
  apply drawing gm
  by_cases cut : ∃ T : Finset (Fin n), M.IsNClique 3 T ∧
    ¬ (M.induce (↑T : Set (Fin n))ᶜ).Preconnected
  · obtain ⟨f,hf,sep⟩ := q M maximal cut
    exact ⟨f, fun i => Finset.mem_union_right _ (hf i), sep⟩
  · obtain ⟨f,hf,sep⟩ := p M maximal cut
    exact ⟨f, fun i => Finset.mem_union_left _ (hf i), sep⟩

end OMA.R_opg_small_universal_point_sets_for_planar_graphs_R1_H2_R1
