import OMAReductions.R_opg_decomposing_an_even_tournament_in_directed_paths_R2

-- Step opg-decomposing-an-even-tournament-in-directed-paths.R2.H1: hypothesis H1 of reduction opg-decomposing-an-even-tournament-in-directed-paths.R2
-- Credit: @zepedroc
-- H1 := ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj],     IsTournament D → Even (Fintype.card V) →     4 * (∑ v : V, ((Finset.univ.filter (fun w => D.Adj v w)).card -           (Finset.univ.filter (fun w => D.Adj w v)).card)) =         Fintype.card V * Fintype.card V →     ∃ (len : Fin (∑ v : V, ((Finset.univ.filter (fun w => D.Adj v w)).card -           (Finset.univ.filter (fun w => D.Adj w v)).card)) → ℕ)       (path : ∀ j, Fin (len j + 1) → V),       (∀ j, IsDirectedPath D (path j)) ∧       ∀ u v, D.Adj u v → ∃! j, OnPath (path j) u v

/-!
# The extremal class `ex(T) = n² / 4`: a direct construction

Write `d⁺`, `d⁻` for out- and in-degrees and let `P` be the set of vertices with `d⁻ < d⁺`,
`Q = Pᶜ`.

**Structure.** Only the vertices of `P` contribute to `ex(T)`. Counting arcs,
`∑_{v ∈ P} d⁺(v) = I + O` and `∑_{v ∈ P} d⁻(v) = I + O'`, where `I` is the number of arcs inside
`P`, `O` the number of arcs `P → Q` and `O'` the number of arcs `Q → P`; moreover
`O + O' = |P| |Q|`. Hence `ex(T) + 2 O' = |P| |Q|`, and `4 ex(T) = (|P| + |Q|)²` forces
`(|P| - |Q|)² + 8 O' = 0`: so `|P| = |Q|`, `ex(T) = |P| |Q|` and every pair `(a, b) ∈ P × Q` is
an arc `a → b`.

**Construction.** Fix a bijection `e : P ≃ Q`. The paths are indexed by the `|P| |Q| = ex(T)`
cross arcs `a → b`: the path of `(a, b)` is

  `[e⁻¹ b →] a → b [→ e a]`,

where the first arc is present iff `e⁻¹ b → a` is an arc of `T` and the last one iff `b → e a`
is. It has 1, 2 or 3 arcs and is vertex-simple (`e⁻¹ b, a ∈ P`, `b, e a ∈ Q`, no loops).
A cross arc `a → b` lies only on the path of `(a, b)`; an arc `x → y` inside `P` lies only on the
path of `(y, e x)`; an arc `x → y` inside `Q` lies only on the path of `(e⁻¹ y, x)`; and there
are no arcs `Q → P`.

The degree-counting set-up (indicator sums over `P` and `Pᶜ`) follows the proof of the sibling
step `R2.H3` by @nunukim; here it is pushed to the equality case.
-/

namespace OMA.TournamentExtremal

open OMA.S_opg_decomposing_an_even_tournament_in_directed_paths

/-- The path `[u →] a → b [→ w]`; the flags say whether the optional end arcs are present. -/
private def mkPath {V : Type} (u a b w : V) (c₁ c₂ : Bool) : Σ ℓ : ℕ, (Fin (ℓ + 1) → V) :=
  match c₁, c₂ with
  | true, true => ⟨3, ![u, a, b, w]⟩
  | true, false => ⟨2, ![u, a, b]⟩
  | false, true => ⟨2, ![a, b, w]⟩
  | false, false => ⟨1, ![a, b]⟩

private theorem onPath_mkPath {V : Type} (u a b w : V) (c₁ c₂ : Bool) (x y : V) :
    OnPath (mkPath u a b w c₁ c₂).2 x y ↔
      (x = a ∧ y = b) ∨ (c₁ = true ∧ x = u ∧ y = a) ∨ (c₂ = true ∧ x = b ∧ y = w) := by
  cases c₁ <;> cases c₂ <;>
    simp [mkPath, OnPath, Fin.exists_fin_succ, eq_comm] <;> tauto

private theorem isPath_mkPath {V : Type} (D : Digraph V) (u a b w : V) (c₁ c₂ : Bool)
    (hab : D.Adj a b) (hne : a ≠ b)
    (h₁ : c₁ = true → D.Adj u a ∧ u ≠ a ∧ u ≠ b)
    (h₂ : c₂ = true → D.Adj b w ∧ b ≠ w ∧ a ≠ w)
    (h₁₂ : u ≠ w) :
    IsDirectedPath D (mkPath u a b w c₁ c₂).2 := by
  cases c₁ <;> cases c₂
  · refine ⟨le_refl _, ?_, ?_⟩
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [mkPath]
    · intro i
      fin_cases i
      simpa [mkPath] using hab
  · obtain ⟨hbw, hbw', haw⟩ := h₂ rfl
    refine ⟨by simp [mkPath], ?_, ?_⟩
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [mkPath]
    · intro i
      fin_cases i <;> simp_all [mkPath]
  · obtain ⟨hua, hua', hub⟩ := h₁ rfl
    refine ⟨by simp [mkPath], ?_, ?_⟩
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [mkPath]
    · intro i
      fin_cases i <;> simp_all [mkPath]
  · obtain ⟨hbw, hbw', haw⟩ := h₂ rfl
    obtain ⟨hua, hua', hub⟩ := h₁ rfl
    refine ⟨by simp [mkPath], ?_, ?_⟩
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [mkPath]
    · intro i
      fin_cases i <;> simp_all [mkPath]

/-- Structure of the extremal class: the positive-excess set `P` and its complement have the
same size, the excess equals `|P| |Pᶜ|`, and all arcs between them go from `P` to `Pᶜ`. -/
private theorem extremal_structure {V : Type} [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] (hT : IsTournament D)
    (hex : 4 * (∑ v : V, ((Finset.univ.filter (fun w => D.Adj v w)).card -
          (Finset.univ.filter (fun w => D.Adj w v)).card)) =
        Fintype.card V * Fintype.card V) :
    ∃ P : Finset V, P.card = Pᶜ.card ∧
      (∑ v : V, ((Finset.univ.filter (fun w => D.Adj v w)).card -
          (Finset.univ.filter (fun w => D.Adj w v)).card)) = P.card * Pᶜ.card ∧
      ∀ a ∈ P, ∀ b ∈ Pᶜ, D.Adj a b := by
  obtain ⟨-, htour⟩ := hT
  let A : V → ℕ := fun v => (Finset.univ.filter (fun w => D.Adj v w)).card
  let B : V → ℕ := fun v => (Finset.univ.filter (fun w => D.Adj w v)).card
  let g : V → V → ℕ := fun v w => if D.Adj v w then 1 else 0
  have hex' : 4 * (∑ v : V, (A v - B v)) = Fintype.card V * Fintype.card V := hex
  have hAg : ∀ v, A v = ∑ w, g v w := fun v => by
    simp only [A, g, Finset.card_filter]
  have hBg : ∀ v, B v = ∑ w, g w v := fun v => by
    simp only [B, g, Finset.card_filter]
  let P : Finset V := Finset.univ.filter (fun v => B v < A v)
  -- only the vertices of `P` contribute to the excess
  have h1 : ∑ v : V, (A v - B v) = ∑ v ∈ P, (A v - B v) := by
    simp only [P]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    split_ifs with h
    · rfl
    · omega
  have h2 : ∑ v ∈ P, (A v - B v) + ∑ v ∈ P, B v = ∑ v ∈ P, A v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    have : B v < A v := (Finset.mem_filter.mp hv).2
    omega
  -- out- and in-degrees over `P`, split into the parts inside and outside `P`
  have h3 : ∑ v ∈ P, A v = ∑ v ∈ P, ∑ w ∈ P, g v w + ∑ v ∈ P, ∑ w ∈ Pᶜ, g v w := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [hAg, Finset.sum_add_sum_compl]
  have h4 : ∑ v ∈ P, B v = ∑ v ∈ P, ∑ w ∈ P, g v w + ∑ v ∈ P, ∑ w ∈ Pᶜ, g w v := by
    rw [Finset.sum_comm (s := P) (t := P), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [hBg, Finset.sum_add_sum_compl]
  -- every pair in `P × Pᶜ` carries exactly one arc
  have h5 : ∑ v ∈ P, ∑ w ∈ Pᶜ, g v w + ∑ v ∈ P, ∑ w ∈ Pᶜ, g w v = P.card * Pᶜ.card := by
    rw [← Finset.sum_add_distrib]
    calc ∑ v ∈ P, (∑ w ∈ Pᶜ, g v w + ∑ w ∈ Pᶜ, g w v) = ∑ _v ∈ P, ∑ _w ∈ Pᶜ, 1 := by
          refine Finset.sum_congr rfl (fun v hv => ?_)
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun w hw => ?_)
          have hne : v ≠ w := by
            rintro rfl
            exact (Finset.mem_compl.mp hw) hv
          have hvw := htour v w hne
          simp only [g]
          by_cases h : D.Adj v w
          · have h' : ¬ D.Adj w v := hvw.mp h
            simp [h, h']
          · have h' : D.Adj w v := by
              by_contra h''
              exact h (hvw.mpr h'')
            simp [h, h']
      _ = P.card * Pᶜ.card := by simp
  have h6 : P.card + Pᶜ.card = Fintype.card V := Finset.card_add_card_compl P
  -- the arithmetic: `ex + 2 O' = p q` and `4 ex = (p + q)²`
  have h7 : ∑ v : V, (A v - B v) + 2 * ∑ v ∈ P, ∑ w ∈ Pᶜ, g w v = P.card * Pᶜ.card := by
    omega
  have h8 : 4 * (∑ v : V, (A v - B v)) = (P.card + Pᶜ.card) * (P.card + Pᶜ.card) := by
    rw [h6]
    exact hex'
  have hO : ∑ v ∈ P, ∑ w ∈ Pᶜ, g w v = 0 := by
    have h7' := h7
    have h8' := h8
    zify at h7' h8'
    have : ((∑ v ∈ P, ∑ w ∈ Pᶜ, g w v : ℕ) : ℤ) ≤ 0 := by
      push_cast
      nlinarith [sq_nonneg ((P.card : ℤ) - Pᶜ.card)]
    exact_mod_cast le_antisymm this (by positivity)
  have hcard : P.card = Pᶜ.card := by
    have h7' := h7
    have h8' := h8
    rw [hO] at h7'
    zify at h7' h8'
    have hsq : ((P.card : ℤ) - Pᶜ.card) ^ 2 = 0 := by nlinarith
    have := pow_eq_zero_iff (two_ne_zero) |>.mp hsq
    omega
  refine ⟨P, hcard, by omega, ?_⟩
  intro a ha b hb
  have hne : a ≠ b := by
    rintro rfl
    exact (Finset.mem_compl.mp hb) ha
  have hz : g b a = 0 :=
    Finset.sum_eq_zero_iff.mp (Finset.sum_eq_zero_iff.mp hO a ha) b hb
  have hba : ¬ D.Adj b a := by
    intro h
    simp [g, h] at hz
  exact (htour a b hne).mpr hba

private theorem main : OMA.R_opg_decomposing_an_even_tournament_in_directed_paths_R2.H1 := by
  intro V _ _ D _ hT _ hex
  obtain ⟨P, hcard, hN, hPQ⟩ := extremal_structure D hT hex
  obtain ⟨hloop, htour⟩ := hT
  have hcard' : Fintype.card ↥P = Fintype.card ↥Pᶜ := by
    rw [Fintype.card_coe, Fintype.card_coe]
    exact hcard
  -- a bijection between the two halves, and an enumeration of the cross arcs
  let e : ↥P ≃ ↥Pᶜ := Fintype.equivOfCardEq hcard'
  have hidx : Fintype.card (↥P × ↥Pᶜ) =
      ∑ v : V, ((Finset.univ.filter (fun w => D.Adj v w)).card -
          (Finset.univ.filter (fun w => D.Adj w v)).card) := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, hN]
  let idx := Fintype.equivFinOfCardEq hidx
  -- the path of the cross arc `a → b`
  let F : ↥P × ↥Pᶜ → Σ ℓ : ℕ, (Fin (ℓ + 1) → V) := fun ab =>
    mkPath ((e.symm ab.2 : ↥P) : V) (ab.1 : V) (ab.2 : V) ((e ab.1 : ↥Pᶜ) : V)
      (decide (D.Adj ((e.symm ab.2 : ↥P) : V) (ab.1 : V)))
      (decide (D.Adj (ab.2 : V) ((e ab.1 : ↥Pᶜ) : V)))
  have hdisj : ∀ (a : ↥P) (b : ↥Pᶜ), (a : V) ≠ (b : V) := by
    intro a b h
    exact (Finset.mem_compl.mp b.2) (h ▸ a.2)
  have hF : ∀ ab, IsDirectedPath D (F ab).2 := by
    rintro ⟨a, b⟩
    refine isPath_mkPath D _ _ _ _ _ _ (hPQ a a.2 b b.2) (hdisj a b) ?_ ?_ (hdisj _ _)
    · intro h
      have h' : D.Adj ((e.symm b : ↥P) : V) (a : V) := of_decide_eq_true h
      exact ⟨h', fun hh => hloop a (hh ▸ h'), hdisj _ _⟩
    · intro h
      have h' : D.Adj (b : V) ((e a : ↥Pᶜ) : V) := of_decide_eq_true h
      exact ⟨h', fun hh => hloop b (hh ▸ h'), hdisj _ _⟩
  have key : ∀ (ab : ↥P × ↥Pᶜ) (x y : V), OnPath (F ab).2 x y ↔
      (x = ab.1 ∧ y = ab.2) ∨
      (D.Adj ((e.symm ab.2 : ↥P) : V) (ab.1 : V) ∧ x = (e.symm ab.2 : ↥P) ∧ y = ab.1) ∨
      (D.Adj (ab.2 : V) ((e ab.1 : ↥Pᶜ) : V) ∧ x = ab.2 ∧ y = (e ab.1 : ↥Pᶜ)) := by
    intro ab x y
    simp only [F]
    rw [onPath_mkPath]
    simp only [decide_eq_true_eq]
  refine ⟨fun j => (F (idx.symm j)).1, fun j => (F (idx.symm j)).2, fun j => hF _, ?_⟩
  intro x y hxy
  -- it suffices to find the unique cross arc whose path carries `x → y`
  suffices h : ∃! ab : ↥P × ↥Pᶜ, OnPath (F ab).2 x y by
    obtain ⟨ab, hab, huniq⟩ := h
    refine ⟨idx ab, ?_, ?_⟩
    · show OnPath (F (idx.symm (idx ab))).2 x y
      rw [Equiv.symm_apply_apply]
      exact hab
    · intro j hj
      have := huniq (idx.symm j) hj
      rw [← this, Equiv.apply_symm_apply]
  by_cases hx : x ∈ P
  · by_cases hy : y ∈ P
    · -- an arc inside `P`: it is the first arc of the path of `(y, e x)`
      refine ⟨(⟨y, hy⟩, e ⟨x, hx⟩), (key _ _ _).mpr ?_, ?_⟩
      · right; left
        simp [hxy]
      · rintro ⟨a, b⟩ hab
        rcases (key _ _ _).mp hab with ⟨-, h2⟩ | ⟨-, h1, h2⟩ | ⟨-, h1, -⟩
        · exact absurd hy (Finset.mem_compl.mp (h2 ▸ b.2))
        · have ha : a = ⟨y, hy⟩ := Subtype.ext h2.symm
          have hb : e.symm b = ⟨x, hx⟩ := Subtype.ext h1.symm
          have hb' : b = e ⟨x, hx⟩ := by rw [← hb, Equiv.apply_symm_apply]
          rw [ha, hb']
        · exact absurd hx (Finset.mem_compl.mp (h1 ▸ b.2))
    · -- a cross arc: it is the middle arc of its own path
      have hy' : y ∈ Pᶜ := Finset.mem_compl.mpr hy
      refine ⟨(⟨x, hx⟩, ⟨y, hy'⟩), (key _ _ _).mpr ?_, ?_⟩
      · left
        exact ⟨rfl, rfl⟩
      · rintro ⟨a, b⟩ hab
        rcases (key _ _ _).mp hab with ⟨h1, h2⟩ | ⟨-, -, h2⟩ | ⟨-, h1, -⟩
        · exact Prod.ext (Subtype.ext h1.symm) (Subtype.ext h2.symm)
        · exact absurd (h2 ▸ a.2) hy
        · exact absurd hx (Finset.mem_compl.mp (h1 ▸ b.2))
  · have hx' : x ∈ Pᶜ := Finset.mem_compl.mpr hx
    by_cases hy : y ∈ P
    · -- there are no arcs from `Pᶜ` to `P`
      have hyx : D.Adj y x := hPQ y hy x hx'
      have hne : x ≠ y := fun h => hloop y (h ▸ hyx)
      exact absurd hyx ((htour x y hne).mp hxy)
    · -- an arc inside `Pᶜ`: it is the last arc of the path of `(e⁻¹ y, x)`
      have hy' : y ∈ Pᶜ := Finset.mem_compl.mpr hy
      refine ⟨(e.symm ⟨y, hy'⟩, ⟨x, hx'⟩), (key _ _ _).mpr ?_, ?_⟩
      · right; right
        simp [hxy]
      · rintro ⟨a, b⟩ hab
        rcases (key _ _ _).mp hab with ⟨h1, -⟩ | ⟨-, -, h2⟩ | ⟨-, h1, h2⟩
        · exact absurd (h1 ▸ a.2) hx
        · exact absurd (h2 ▸ a.2) hy
        · have hb : b = ⟨x, hx'⟩ := Subtype.ext h1.symm
          have ha : e a = ⟨y, hy'⟩ := Subtype.ext h2.symm
          have ha' : a = e.symm ⟨y, hy'⟩ := by rw [← ha, Equiv.symm_apply_apply]
          rw [ha', hb]

end OMA.TournamentExtremal

theorem OMA.solution : OMA.R_opg_decomposing_an_even_tournament_in_directed_paths_R2.H1 :=
  OMA.TournamentExtremal.main
