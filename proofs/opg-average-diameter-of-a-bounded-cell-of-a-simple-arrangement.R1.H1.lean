import OMAReductions.R_opg_average_diameter_of_a_bounded_cell_of_a_simple_arrangement_R1

/-!
# Proof of `opg-average-diameter-of-a-bounded-cell-of-a-simple-arrangement.R1.H1`

Proves the Deza-Terlaky-Zinchenko average diameter bound for simple hyperplane arrangements
in the planar regime (`d = 2`) and the small-excess regime (`n ≤ d + 2`, `2 ≤ d`):

1. **Small-excess regime (`n = d + 1` and `n = d + 2`, `2 ≤ d`)**:
   - When `n = d + 1`, any two distinct vertices of a bounded cell share `d - 1` hyperplanes,
     so the cell edge graph is complete and has diameter at most `1 ≤ d`.
   - When `n = d + 2`, any two non-adjacent vertices `v, w` share `d - 2` hyperplanes; shooting
     a ray from `v` along the 1-dimensional intersection of `d - 1` hyperplanes into the cell
     must hit one of the two hyperplanes through `w` (by boundedness), yielding a common neighbor
     vertex `u` in the cell and hence diameter at most `2 ≤ d`.
2. **Planar regime (`d = 2`, `3 ≤ n`)**:
   - An orthogonal rotation and normal-sign normalization puts every line in the form
     `y = m_i x + c_i` with distinct slopes and pairwise distinct vertex `x`-coordinates.
   - Every bounded cell's edge graph is finite, connected, and `2`-regular, hence a cycle of
     diameter at most `|V_σ| / 2`.
   - Each of the `N = n(n - 1)/2` crossings `v` has four incident cells `LEFT(v)`, `RIGHT(v)`,
     `BELOW(v)`, `ABOVE(v)`. The `LEFT` and `RIGHT` incidences biject bounded cells with all
     vertices outside the `n - 1` left-unbounded (resp. right-unbounded) cells, giving
     `F_bdd = N - (n - 1)`. Meanwhile, the leftmost and rightmost crossings on each of the `n`
     lines inject into unbounded `BELOW`/`ABOVE` incidences with overlap at most `2` (only the
     bottom-most and top-most unbounded cells), forcing at least `2(n - 1)` unbounded vertical
     incidences and hence `∑_{σ bdd} |V_σ| ≤ 4 * F_bdd`, so `∑_{σ bdd} cellDiam σ ≤ 2 * F_bdd`.
-/

namespace OMA.P_opg_average_diameter_of_a_bounded_cell_of_a_simple_arrangement_R1_H1

open OMA.S_opg_average_diameter_of_a_bounded_cell_of_a_simple_arrangement
open scoped Classical

/- ### Part 1: Graph diameter helpers and cycle diameter bound -/

private lemma diam_le_of_forall_exists_walk {α : Type} {G : SimpleGraph α} {k : ℕ}
    (h : ∀ u v : α, ∃ p : G.Walk u v, p.length ≤ k) : G.diam ≤ k := by
  unfold SimpleGraph.diam
  apply ENat.toNat_le_of_le_natCast
  rw [SimpleGraph.ediam_le_iff]
  intro u v
  obtain ⟨p, hp⟩ := h u v
  exact (SimpleGraph.edist_le p).trans (Nat.cast_le.mpr hp)

private lemma edist_le_of_iso {α β : Type} {G : SimpleGraph α} {H : SimpleGraph β}
    (e : G ≃g H) (u v : α) : G.edist u v ≤ H.edist (e u) (e v) := by
  unfold SimpleGraph.edist
  refine le_iInf fun q => ?_
  let p : G.Walk u v := (q.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v)
  refine iInf_le_of_le p ?_
  dsimp [p]
  rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map]

private lemma ediam_eq_of_iso {α β : Type} {G : SimpleGraph α} {H : SimpleGraph β}
    (e : G ≃g H) : G.ediam = H.ediam := by
  have hle : ∀ {γ δ : Type} {G₁ : SimpleGraph γ} {G₂ : SimpleGraph δ} (f : G₁ ≃g G₂),
      G₁.ediam ≤ G₂.ediam := by
    intro γ δ G₁ G₂ f
    rw [SimpleGraph.ediam_le_iff]
    intro u v
    calc G₁.edist u v ≤ G₂.edist (f u) (f v) := edist_le_of_iso f u v
      _ ≤ G₂.eccent (f u) := le_iSup (fun w => G₂.edist (f u) w) (f v)
      _ ≤ G₂.ediam := le_iSup (fun w => G₂.eccent w) (f u)
  exact le_antisymm (hle e) (hle e.symm)

private lemma diam_eq_of_iso {α β : Type} {G : SimpleGraph α} {H : SimpleGraph β}
    (e : G ≃g H) : G.diam = H.diam := by
  unfold SimpleGraph.diam
  rw [ediam_eq_of_iso e]

private lemma two_mul_diam_le_card_of_two_regular {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hreg : ∀ v : V, (G.neighborFinset v).card = 2) :
    2 * G.diam ≤ Fintype.card V := by
  obtain ⟨u₀⟩ := hconn.nonempty
  have hdeg_pos : ∀ v : V, (G.neighborFinset v).Nonempty := fun v =>
    Finset.card_pos.mp (by rw [hreg v]; decide)
  have hnext : ∀ v prev : V, G.Adj prev v →
      ∃ w : V, G.Adj v w ∧ w ≠ prev := by
    intro v prev hadj
    have hprev_mem : prev ∈ G.neighborFinset v := (G.mem_neighborFinset v prev).mpr hadj.symm
    have hcard : ((G.neighborFinset v).erase prev).card = 1 := by
      rw [Finset.card_erase_of_mem hprev_mem, hreg v]
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset v).erase prev).card)
    rw [Finset.mem_erase, G.mem_neighborFinset] at hw
    exact ⟨w, hw.2, hw.1⟩
  let u₁ : V := (hdeg_pos u₀).choose
  have hu₀₁ : G.Adj u₀ u₁ := (G.mem_neighborFinset u₀ u₁).mp (hdeg_pos u₀).choose_spec
  let State := Σ' (p : V × V), G.Adj p.1 p.2
  let step : State → State := fun s =>
    let hex := hnext s.1.2 s.1.1 s.2
    ⟨(s.1.2, hex.choose), hex.choose_spec.1⟩
  let seq : ℕ → State := fun m => Nat.iterate step m ⟨(u₀, u₁), hu₀₁⟩
  have hseq_succ : ∀ m : ℕ, seq (m + 1) = step (seq m) := fun m =>
    Function.iterate_succ_apply' step m ⟨(u₀, u₁), hu₀₁⟩
  let f : ℕ → V := fun m => (seq m).1.1
  have hf_succ : ∀ m : ℕ, (seq m).1.2 = f (m + 1) := by
    intro m
    dsimp only [f]
    rw [hseq_succ m]
  have hf_adj : ∀ m : ℕ, G.Adj (f m) (f (m + 1)) := by
    intro m
    rw [← hf_succ m]
    exact (seq m).2
  have hf_ne2 : ∀ m : ℕ, f (m + 2) ≠ f m := by
    intro m
    have h1 : f (m + 2) = (step (seq m)).1.2 := by
      rw [← hf_succ (m + 1), hseq_succ m]
    rw [h1]
    exact (hnext (seq m).1.2 (seq m).1.1 (seq m).2).choose_spec.2
  have hex_rep : ∃ b : ℕ, 1 ≤ b ∧ ∃ a < b, f a = f b := by
    by_contra hno
    have hinj : Function.Injective f := by
      intro a b hab
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exfalso; exact hno ⟨b, by omega, a, hlt, hab⟩
      · rfl
      · exfalso; exact hno ⟨a, by omega, b, hgt, hab.symm⟩
    exact absurd (Finite.of_fintype V) (not_finite_iff_infinite.mpr (Infinite.of_injective f hinj))
  let p : ℕ := Nat.find hex_rep
  have hp_spec : 1 ≤ p ∧ ∃ a < p, f a = f p := Nat.find_spec hex_rep
  have hp_min : ∀ b < p, 1 ≤ b → ∀ a < b, f a ≠ f b := by
    intro b hbp hb1 a hab heq
    exact Nat.find_min hex_rep hbp ⟨hb1, a, hab, heq⟩
  obtain ⟨a₀, ha₀_lt, ha₀_eq⟩ := hp_spec.2
  have hp_ge3 : 3 ≤ p := by
    have h1 : p ≠ 1 := by
      intro hp1
      have ha0 : a₀ = 0 := by omega
      rw [ha0, hp1] at ha₀_eq
      exact G.ne_of_adj (hf_adj 0) ha₀_eq
    have h2 : p ≠ 2 := by
      intro hp2
      rw [hp2] at ha₀_eq ha₀_lt
      have hcases : a₀ = 0 ∨ a₀ = 1 := by omega
      rcases hcases with rfl | rfl
      · exact hf_ne2 0 ha₀_eq.symm
      · exact G.ne_of_adj (hf_adj 1) ha₀_eq
    omega
  have ha₀_zero : a₀ = 0 := by
    by_contra ha₀_pos
    have ha1 : 1 ≤ a₀ := by omega
    have hnbr_set : G.neighborFinset (f a₀) = {f (a₀ - 1), f (a₀ + 1)} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        rw [Finset.mem_insert, Finset.mem_singleton] at hy
        rw [G.mem_neighborFinset]
        rcases hy with rfl | rfl
        · have h := hf_adj (a₀ - 1)
          rw [show a₀ - 1 + 1 = a₀ by omega] at h
          exact h.symm
        · exact hf_adj a₀
      · have hne_pair : f (a₀ - 1) ≠ f (a₀ + 1) := by
          have h := hf_ne2 (a₀ - 1)
          rw [show a₀ - 1 + 2 = a₀ + 1 by omega] at h
          exact h.symm
        rw [hreg, Finset.card_pair hne_pair]
    have hpm1_adj : G.Adj (f a₀) (f (p - 1)) := by
      rw [ha₀_eq]
      have h := hf_adj (p - 1)
      rw [show p - 1 + 1 = p by omega] at h
      exact h.symm
    have hpm1_mem : f (p - 1) ∈ ({f (a₀ - 1), f (a₀ + 1)} : Finset V) := by
      rw [← hnbr_set, G.mem_neighborFinset]
      exact hpm1_adj
    rw [Finset.mem_insert, Finset.mem_singleton] at hpm1_mem
    rcases hpm1_mem with h1 | h2
    · exact hp_min (p - 1) (by omega) (by omega) (a₀ - 1) (by omega) h1.symm
    · by_cases hlt : a₀ + 1 < p - 1
      · exact hp_min (p - 1) (by omega) (by omega) (a₀ + 1) hlt h2.symm
      · have hne_pm1 : a₀ ≠ p - 1 := by
          intro he
          rw [he] at ha₀_eq
          have h := hf_adj (p - 1)
          rw [show p - 1 + 1 = p by omega] at h
          exact G.ne_of_adj h ha₀_eq
        have heq_idx : a₀ + 2 = p := by omega
        have h := hf_ne2 a₀
        rw [heq_idx] at h
        exact h ha₀_eq.symm
  have hfp_eq : f p = f 0 := by rw [← ha₀_zero]; exact ha₀_eq.symm
  have hf_inj_range : Set.InjOn f (Finset.range p : Set ℕ) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exfalso; exact hp_min j hj (by omega) i hlt hij
    · rfl
    · exfalso; exact hp_min i hi (by omega) j hgt hij.symm
  let S : Finset V := (Finset.range p).image f
  have hS_closed : ∀ x ∈ S, ∀ y : V, G.Adj x y → y ∈ S := by
    intro x hx y hxy
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range] at hm
    have hex_pair : ∃ a b : V, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ G.Adj (f m) a ∧ G.Adj (f m) b := by
      by_cases hm0 : m = 0
      · subst hm0
        refine ⟨f 1, f (p - 1), Finset.mem_image_of_mem f (Finset.mem_range.mpr (by omega)),
          Finset.mem_image_of_mem f (Finset.mem_range.mpr (by omega)), ?_, hf_adj 0, ?_⟩
        · intro heq
          have := hf_inj_range (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) heq
          omega
        · rw [← hfp_eq]
          have h := hf_adj (p - 1)
          rw [show p - 1 + 1 = p by omega] at h
          exact h.symm
      · by_cases hmlast : m = p - 1
        · subst hmlast
          refine ⟨f (p - 2), f 0, Finset.mem_image_of_mem f (Finset.mem_range.mpr (by omega)),
            Finset.mem_image_of_mem f (Finset.mem_range.mpr (by omega)), ?_, ?_, ?_⟩
          · intro heq
            have := hf_inj_range (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) heq
            omega
          · have h := hf_adj (p - 2)
            rw [show p - 2 + 1 = p - 1 by omega] at h
            exact h.symm
          · rw [← hfp_eq]
            have h := hf_adj (p - 1)
            rw [show p - 1 + 1 = p by omega] at h
            exact h
        · refine ⟨f (m - 1), f (m + 1), Finset.mem_image_of_mem f (Finset.mem_range.mpr (by omega)),
            Finset.mem_image_of_mem f (Finset.mem_range.mpr (by omega)), ?_, ?_, hf_adj m⟩
          · intro heq
            have := hf_inj_range (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) heq
            omega
          · have h := hf_adj (m - 1)
            rw [show m - 1 + 1 = m by omega] at h
            exact h.symm
    obtain ⟨a, b, haS, hbS, hab, hma, hmb⟩ := hex_pair
    have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset (f m) := by
      intro z hz
      rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [G.mem_neighborFinset]
      rcases hz with rfl | rfl
      · exact hma
      · exact hmb
    have heq_nbr : ({a, b} : Finset V) = G.neighborFinset (f m) :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hreg, Finset.card_pair hab])
    have hy_mem : y ∈ ({a, b} : Finset V) := by
      rw [heq_nbr, G.mem_neighborFinset]
      exact hxy
    rw [Finset.mem_insert, Finset.mem_singleton] at hy_mem
    rcases hy_mem with rfl | rfl <;> assumption
  have hS_univ : S = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro v
    obtain ⟨w⟩ := hconn.preconnected (f 0) v
    have hwalk : ∀ {x z : V}, G.Walk x z → x ∈ S → z ∈ S := by
      intro x z q
      induction q with
      | nil => intro hx; exact hx
      | cons hstep _ ih => intro hx; exact ih (hS_closed _ hx _ hstep)
    exact hwalk w (Finset.mem_image_of_mem f (Finset.mem_range.mpr (by omega)))
  have hp_card : p = Fintype.card V := by
    calc p = (Finset.range p).card := (Finset.card_range p).symm
      _ = S.card := (Finset.card_image_of_injOn hf_inj_range).symm
      _ = Fintype.card V := by rw [hS_univ, Finset.card_univ]
  have hwalk_seg : ∀ i j : ℕ, i ≤ j → ∃ q : G.Walk (f i) (f j), q.length = j - i := by
    intro i j hij
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction d with
    | zero => exact ⟨SimpleGraph.Walk.nil, by simp⟩
    | succ d ih =>
      obtain ⟨q, hq⟩ := ih (by omega)
      refine ⟨q.append (SimpleGraph.Walk.cons (hf_adj (i + d)) SimpleGraph.Walk.nil), ?_⟩
      rw [SimpleGraph.Walk.length_append, hq]
      simp
  have hdiam_le : G.diam ≤ p / 2 := by
    apply diam_le_of_forall_exists_walk
    intro v w
    have hv : v ∈ S := by rw [hS_univ]; exact Finset.mem_univ v
    have hw : w ∈ S := by rw [hS_univ]; exact Finset.mem_univ w
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
    rw [Finset.mem_range] at hi hj
    have hpair : ∀ a b : ℕ, a < p → b < p → a ≤ b →
        ∃ q : G.Walk (f a) (f b), q.length ≤ p / 2 := by
      intro a b ha hb hab
      by_cases hle : b - a ≤ p / 2
      · obtain ⟨q, hq⟩ := hwalk_seg a b hab
        exact ⟨q, hq ▸ hle⟩
      · obtain ⟨q1, hq1⟩ := hwalk_seg b p hb.le
        obtain ⟨q2, hq2⟩ := hwalk_seg 0 a (Nat.zero_le a)
        let q1' : G.Walk (f b) (f 0) := q1.copy rfl hfp_eq
        let q : G.Walk (f b) (f a) := q1'.append q2
        refine ⟨q.reverse, ?_⟩
        rw [SimpleGraph.Walk.length_reverse]
        dsimp [q, q1']
        rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_copy, hq1, hq2]
        omega
    rcases le_total i j with hij | hji
    · exact hpair i j hi hj hij
    · obtain ⟨q, hq⟩ := hpair j i hj hi hji
      exact ⟨q.reverse, by rw [SimpleGraph.Walk.length_reverse]; exact hq⟩
  omega

/- ### Part 2: Small-excess regime (`n ≤ d + 2`, `2 ≤ d`) -/

private lemma unbounded_ray_contradiction {d : ℕ} {S : Set (E d)}
    (hB : Bornology.IsBounded S) (p v : E d) (hv : v ≠ 0)
    (hray : ∀ t : ℝ, 0 < t → p + t • v ∈ S) : False := by
  rcases hB.exists_norm_le with ⟨R, hR⟩
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let t : ℝ := (max R 0 + ‖p‖ + 1) / ‖v‖
  have ht_pos : 0 < t := by
    apply div_pos _ hv_pos
    have h1 : 0 ≤ max R 0 := le_max_right R 0
    have h2 : 0 ≤ ‖p‖ := norm_nonneg p
    linarith
  have hmem : p + t • v ∈ S := hray t ht_pos
  have hle_R : ‖p + t • v‖ ≤ R := hR (p + t • v) hmem
  have htv_norm : ‖t • v‖ = max R 0 + ‖p‖ + 1 := by
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
    exact div_mul_cancel₀ _ hv_pos.ne'
  have htri : ‖t • v‖ ≤ ‖p + t • v‖ + ‖p‖ :=
    calc ‖t • v‖ = ‖(p + t • v) - p‖ := congr_arg norm (by abel)
      _ ≤ ‖p + t • v‖ + ‖p‖ := norm_sub_le (p + t • v) p
  have hR_max : R ≤ max R 0 := le_max_left R 0
  linarith

private lemma simple_through_inj {d n : ℕ} {A : Arrangement d n} (hS : A.Simple)
    {x y : E d} (hx : (A.through x).card = d) (hsub : A.through x ⊆ A.through y) :
    x = y := by
  obtain ⟨p, -, hp_uniq⟩ := hS.1 (A.through x) hx
  have hxp : x = p := hp_uniq x (Finset.Subset.refl _)
  have hyp : y = p := hp_uniq y hsub
  exact hxp.trans hyp.symm

private lemma simple_through_eq_of_subset {d n : ℕ} {A : Arrangement d n} (hS : A.Simple)
    {x : E d} {S : Finset (Fin n)} (hcard : S.card = d) (hsub : S ⊆ A.through x) :
    A.through x = S :=
  (Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact hS.2 x)).symm

private lemma cellDiam_le_two_of_le_add_two {d n : ℕ} (hd : 2 ≤ d) (hn : n ≤ d + 2)
    {A : Arrangement d n} (hS : A.Simple) {σ : Fin n → Bool}
    (hB : A.IsBoundedCell σ) : A.cellDiam σ ≤ 2 := by
  apply diam_le_of_forall_exists_walk
  intro v w
  by_cases hvw : v = w
  · subst hvw
    exact ⟨SimpleGraph.Walk.nil, by simp⟩
  have hv_card : (A.through v.1).card = d := v.2.2
  have hw_card : (A.through w.1).card = d := w.2.2
  have hinter_lt : (A.through v.1 ∩ A.through w.1).card < d := by
    have hle : (A.through v.1 ∩ A.through w.1).card ≤ d :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq hv_card
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      have h1 : A.through v.1 ∩ A.through w.1 = A.through v.1 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hv_card, heq])
      have hsub : A.through v.1 ⊆ A.through w.1 := by
        rw [← h1]
        exact Finset.inter_subset_right
      exact hvw (Subtype.ext (simple_through_inj hS hv_card hsub))
  have hunion_le : (A.through v.1 ∪ A.through w.1).card ≤ d + 2 :=
    (Finset.card_le_univ _).trans (by rw [Fintype.card_fin]; exact hn)
  have hinter_ge : d - 2 ≤ (A.through v.1 ∩ A.through w.1).card := by
    have h := Finset.card_union_add_card_inter (A.through v.1) (A.through w.1)
    omega
  by_cases hadj_card : (A.through v.1 ∩ A.through w.1).card + 1 = d
  · have hadj : (A.cellGraph σ).Adj v w := by
      unfold Arrangement.cellGraph
      rw [SimpleGraph.fromRel_adj]
      exact ⟨hvw, Or.inl hadj_card⟩
    exact ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, by simp⟩
  · have hinter_eq : (A.through v.1 ∩ A.through w.1).card = d - 2 := by omega
    have hunion_card : (A.through v.1 ∪ A.through w.1).card = d + 2 := by
      have h := Finset.card_union_add_card_inter (A.through v.1) (A.through w.1)
      omega
    have hn_eq : n = d + 2 := by
      have := Finset.card_le_univ (A.through v.1 ∪ A.through w.1)
      rw [Fintype.card_fin, hunion_card] at this
      omega
    have hunion_univ : A.through v.1 ∪ A.through w.1 = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Fintype.card_fin, hunion_card, hn_eq])
    have hdiff_v_card : (A.through v.1 \ A.through w.1).card = 2 := by
      have h := Finset.card_sdiff_add_card_inter (A.through v.1) (A.through w.1)
      omega
    have hdiff_w_card : (A.through w.1 \ A.through v.1).card = 2 := by
      have h := Finset.card_sdiff_add_card_inter (A.through w.1) (A.through v.1)
      rw [Finset.inter_comm] at h
      omega
    obtain ⟨i₁, i₂, hi_ne, hi_eq⟩ := Finset.card_eq_two.mp hdiff_v_card
    obtain ⟨j₁, j₂, hj_ne, hj_eq⟩ := Finset.card_eq_two.mp hdiff_w_card
    let C : Finset (Fin n) := A.through v.1 ∩ A.through w.1
    have hC_card : C.card = d - 2 := hinter_eq
    have hi₁_mem : i₁ ∈ A.through v.1 \ A.through w.1 := by rw [hi_eq]; simp
    have hi₂_mem : i₂ ∈ A.through v.1 \ A.through w.1 := by rw [hi_eq]; simp
    have hj₁_mem : j₁ ∈ A.through w.1 \ A.through v.1 := by rw [hj_eq]; simp
    have hj₂_mem : j₂ ∈ A.through w.1 \ A.through v.1 := by rw [hj_eq]; simp
    have hi₂_notC : i₂ ∉ C := fun h => (Finset.mem_sdiff.mp hi₂_mem).2 (Finset.mem_inter.mp h).2
    let S : Finset (Fin n) := insert i₂ C
    have hS_card : S.card = d - 1 := by
      rw [Finset.card_insert_of_notMem hi₂_notC, hC_card]
      omega
    let eS : Fin (d - 1) ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS_card])).symm
    let L : E d →ₗ[ℝ] (Fin (d - 1) → ℝ) :=
      { toFun := fun y k => inner ℝ (A.a (eS k).1) y
        map_add' := fun x y => by ext k; exact inner_add_right _ x y
        map_smul' := fun c x => by ext k; simp [inner_smul_right] }
    have hfin_lt : Module.finrank ℝ (Fin (d - 1) → ℝ) < Module.finrank ℝ (E d) := by
      rw [Module.finrank_fin_fun ℝ, finrank_euclideanSpace_fin]
      omega
    obtain ⟨r₀, hr₀_ker, hr₀_ne⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hfin_lt)
    have hr₀_orth : ∀ k ∈ S, inner ℝ (A.a k) r₀ = 0 := by
      intro k hk
      have hker := congr_fun (LinearMap.mem_ker.mp hr₀_ker) (eS.symm ⟨k, hk⟩)
      change inner ℝ (A.a (eS (eS.symm ⟨k, hk⟩)).1) r₀ = 0 at hker
      simpa using hker
    have hr₀_i₁_ne : inner ℝ (A.a i₁) r₀ ≠ 0 := by
      intro h0
      have hsub : A.through v.1 ⊆ A.through (v.1 + r₀) := by
        intro k hk
        rw [Arrangement.through, Finset.mem_filter]
        refine ⟨Finset.mem_univ k, ?_⟩
        have hvk : inner ℝ (A.a k) v.1 = A.b k := (Finset.mem_filter.mp hk).2
        have hkr : inner ℝ (A.a k) r₀ = 0 := by
          by_cases hkw : k ∈ A.through w.1
          · exact hr₀_orth k (Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hk, hkw⟩))
          · have hkdiff : k ∈ A.through v.1 \ A.through w.1 := Finset.mem_sdiff.mpr ⟨hk, hkw⟩
            rw [hi_eq, Finset.mem_insert, Finset.mem_singleton] at hkdiff
            rcases hkdiff with hk1 | hk2
            · rw [hk1]; exact h0
            · rw [hk2]; exact hr₀_orth i₂ (Finset.mem_insert_self i₂ C)
        rw [inner_add_right, hvk, hkr, add_zero]
      have heq := simple_through_inj hS hv_card hsub
      exact hr₀_ne (by
        have h1 : v.1 + r₀ = v.1 + 0 := by rw [add_zero]; exact heq.symm
        exact add_left_cancel h1)
    let sgn : Fin n → ℝ := fun k => if σ k then 1 else -1
    have hsgn_ne : ∀ k, sgn k ≠ 0 := fun k => by dsimp [sgn]; split_ifs <;> norm_num
    let f : Fin n → E d → ℝ := fun k x => sgn k * (inner ℝ (A.a k) x - A.b k)
    have hf_closed : ∀ x, x ∈ A.closedRegion σ ↔ ∀ k, 0 ≤ f k x := by
      intro x
      constructor
      · intro hx k
        have hxk := hx k
        dsimp [f, sgn]
        cases hσ : σ k <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hxk ⊢ <;> linarith
      · intro hx k
        have hxk := hx k
        dsimp [f, sgn] at hxk
        cases hσ : σ k <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hxk ⊢ <;> linarith
    have hf_open : ∀ x, x ∈ A.region σ ↔ ∀ k, 0 < f k x := by
      intro x
      constructor
      · intro hx k
        have hxk := hx k
        dsimp [f, sgn]
        cases hσ : σ k <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hxk ⊢ <;> linarith
      · intro hx k
        have hxk := hx k
        dsimp [f, sgn] at hxk
        cases hσ : σ k <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hxk ⊢ <;> linarith
    have hf_add : ∀ k x (t : ℝ) (dir : E d),
        f k (x + t • dir) = f k x + t * (sgn k * inner ℝ (A.a k) dir) := by
      intro k x t dir
      dsimp [f]
      rw [inner_add_right, inner_smul_right]
      ring
    let c₀ : ℝ := sgn i₁ * inner ℝ (A.a i₁) r₀
    have hc₀_ne : c₀ ≠ 0 := mul_ne_zero (hsgn_ne i₁) hr₀_i₁_ne
    let r : E d := c₀⁻¹ • r₀
    have hr_ne : r ≠ 0 := smul_ne_zero (inv_ne_zero hc₀_ne) hr₀_ne
    have hr_orth : ∀ k ∈ S, inner ℝ (A.a k) r = 0 := by
      intro k hk
      dsimp [r]
      rw [inner_smul_right, hr₀_orth k hk, mul_zero]
    have hr_i₁ : sgn i₁ * inner ℝ (A.a i₁) r = 1 := by
      dsimp [r]
      rw [inner_smul_right]
      have : sgn i₁ * (c₀⁻¹ * inner ℝ (A.a i₁) r₀) = c₀⁻¹ * c₀ := by dsimp [c₀]; ring
      rw [this, inv_mul_cancel₀ hc₀_ne]
    let g₁ : ℝ := sgn j₁ * inner ℝ (A.a j₁) r
    let g₂ : ℝ := sgn j₂ * inner ℝ (A.a j₂) r
    have hclass : ∀ k : Fin n, k ∈ S ∨ k = i₁ ∨ k = j₁ ∨ k = j₂ := by
      intro k
      by_cases hkS : k ∈ S
      · exact Or.inl hkS
      · by_cases hki₁ : k = i₁
        · exact Or.inr (Or.inl hki₁)
        · right; right
          have hk_univ : k ∈ A.through v.1 ∪ A.through w.1 := by
            rw [hunion_univ]; exact Finset.mem_univ k
          have hk_diff : k ∈ A.through w.1 \ A.through v.1 := by
            rw [Finset.mem_sdiff]
            refine ⟨?_, ?_⟩
            · rcases Finset.mem_union.mp hk_univ with hkv | hkw
              · exfalso
                by_cases hkw' : k ∈ A.through w.1
                · exact hkS (Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hkv, hkw'⟩))
                · have hmem := Finset.mem_sdiff.mpr ⟨hkv, hkw'⟩
                  rw [hi_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
                  rcases hmem with hk1 | hk2
                  · exact hki₁ hk1
                  · exact hkS (by rw [hk2]; exact Finset.mem_insert_self i₂ C)
              · exact hkw
            · intro hkv
              have hkw : k ∈ A.through w.1 := by
                rcases Finset.mem_union.mp hk_univ with _ | hkw
                · by_contra hnw
                  have hmem := Finset.mem_sdiff.mpr ⟨hkv, hnw⟩
                  rw [hi_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
                  rcases hmem with hk1 | hk2
                  · exact hki₁ hk1
                  · exact hkS (by rw [hk2]; exact Finset.mem_insert_self i₂ C)
                · exact hkw
              exact hkS (Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hkv, hkw⟩))
          rw [hj_eq, Finset.mem_insert, Finset.mem_singleton] at hk_diff
          exact hk_diff
    have hg_neg : g₁ < 0 ∨ g₂ < 0 := by
      by_contra hnot
      push Not at hnot
      obtain ⟨hg₁, hg₂⟩ := hnot
      obtain ⟨x₀, hx₀⟩ := hB.1
      have hx₀_pos : ∀ k, 0 < f k x₀ := (hf_open x₀).mp hx₀
      refine unbounded_ray_contradiction hB.2 x₀ r hr_ne fun t ht => ?_
      rw [hf_open]
      intro k
      rw [hf_add]
      rcases hclass k with hkS | hk1 | hk2 | hk3
      · rw [hr_orth k hkS, mul_zero, mul_zero, add_zero]; exact hx₀_pos k
      · rw [hk1, hr_i₁, mul_one]; linarith [hx₀_pos i₁]
      · rw [hk2]; change 0 < f j₁ x₀ + t * g₁
        have : 0 ≤ t * g₁ := mul_nonneg ht.le hg₁
        linarith [hx₀_pos j₁]
      · rw [hk3]; change 0 < f j₂ x₀ + t * g₂
        have : 0 ≤ t * g₂ := mul_nonneg ht.le hg₂
        linarith [hx₀_pos j₂]
    have hv_nn : ∀ k, 0 ≤ f k v.1 := (hf_closed v.1).mp v.2.1
    have hj₁_pos : 0 < f j₁ v.1 := by
      have hne : f j₁ v.1 ≠ 0 := by
        intro h0
        have heq0 : inner ℝ (A.a j₁) v.1 - A.b j₁ = 0 :=
          (mul_eq_zero.mp h0).resolve_left (hsgn_ne j₁)
        have hmem : j₁ ∈ A.through v.1 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub_eq_zero.mp heq0⟩
        exact (Finset.mem_sdiff.mp hj₁_mem).2 hmem
      exact lt_of_le_of_ne (hv_nn j₁) hne.symm
    have hj₂_pos : 0 < f j₂ v.1 := by
      have hne : f j₂ v.1 ≠ 0 := by
        intro h0
        have heq0 : inner ℝ (A.a j₂) v.1 - A.b j₂ = 0 :=
          (mul_eq_zero.mp h0).resolve_left (hsgn_ne j₂)
        have hmem : j₂ ∈ A.through v.1 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub_eq_zero.mp heq0⟩
        exact (Finset.mem_sdiff.mp hj₂_mem).2 hmem
      exact lt_of_le_of_ne (hv_nn j₂) hne.symm
    have hzero_t : ∀ (c g : ℝ), g < 0 → c + (c / (-g)) * g = 0 := by
      intro c g hg
      have hgne : g ≠ 0 := hg.ne
      field_simp [hgne]; ring
    have hex_hit : ∃ (t : ℝ) (j : Fin n), 0 < t ∧ (j = j₁ ∨ j = j₂) ∧
        f j (v.1 + t • r) = 0 ∧ 0 ≤ f j₁ (v.1 + t • r) ∧ 0 ≤ f j₂ (v.1 + t • r) := by
      by_cases hg₁ : g₁ < 0
      · by_cases hg₂ : g₂ < 0
        · by_cases hcmp : f j₁ v.1 / (-g₁) ≤ f j₂ v.1 / (-g₂)
          · let t := f j₁ v.1 / (-g₁)
            have ht : 0 < t := div_pos hj₁_pos (neg_pos.mpr hg₁)
            have hz : f j₁ (v.1 + t • r) = 0 := by
              rw [hf_add]; exact hzero_t (f j₁ v.1) g₁ hg₁
            refine ⟨t, j₁, ht, Or.inl rfl, hz, le_of_eq hz.symm, ?_⟩
            rw [hf_add]
            change 0 ≤ f j₂ v.1 + t * g₂
            have hmul : t * (-g₂) ≤ f j₂ v.1 := (le_div_iff₀ (neg_pos.mpr hg₂)).mp hcmp
            linarith
          · let t := f j₂ v.1 / (-g₂)
            have ht : 0 < t := div_pos hj₂_pos (neg_pos.mpr hg₂)
            have hz : f j₂ (v.1 + t • r) = 0 := by
              rw [hf_add]; exact hzero_t (f j₂ v.1) g₂ hg₂
            refine ⟨t, j₂, ht, Or.inr rfl, hz, ?_, le_of_eq hz.symm⟩
            rw [hf_add]
            change 0 ≤ f j₁ v.1 + t * g₁
            have hmul : t * (-g₁) ≤ f j₁ v.1 :=
              (le_div_iff₀ (neg_pos.mpr hg₁)).mp (le_of_not_ge hcmp)
            linarith
        · let t := f j₁ v.1 / (-g₁)
          have ht : 0 < t := div_pos hj₁_pos (neg_pos.mpr hg₁)
          have hg₂_nn : 0 ≤ g₂ := le_of_not_gt hg₂
          have hz : f j₁ (v.1 + t • r) = 0 := by
            rw [hf_add]; exact hzero_t (f j₁ v.1) g₁ hg₁
          refine ⟨t, j₁, ht, Or.inl rfl, hz, le_of_eq hz.symm, ?_⟩
          rw [hf_add]
          change 0 ≤ f j₂ v.1 + t * g₂
          have : 0 ≤ t * g₂ := mul_nonneg ht.le hg₂_nn
          linarith
      · have hg₂ : g₂ < 0 := hg_neg.resolve_left hg₁
        have hg₁_nn : 0 ≤ g₁ := le_of_not_gt hg₁
        let t := f j₂ v.1 / (-g₂)
        have ht : 0 < t := div_pos hj₂_pos (neg_pos.mpr hg₂)
        have hz : f j₂ (v.1 + t • r) = 0 := by
          rw [hf_add]; exact hzero_t (f j₂ v.1) g₂ hg₂
        refine ⟨t, j₂, ht, Or.inr rfl, hz, ?_, le_of_eq hz.symm⟩
        rw [hf_add]
        change 0 ≤ f j₁ v.1 + t * g₁
        have : 0 ≤ t * g₁ := mul_nonneg ht.le hg₁_nn
        linarith
    obtain ⟨t, jb, ht_pos, hjb_cases, hjb_zero, hj₁_nn, hj₂_nn⟩ := hex_hit
    let u : E d := v.1 + t • r
    have hu_closed : u ∈ A.closedRegion σ := by
      rw [hf_closed]
      intro k
      rcases hclass k with hkS | hk1 | hk2 | hk3
      · rw [hf_add, hr_orth k hkS, mul_zero, mul_zero, add_zero]; exact hv_nn k
      · rw [hk1, hf_add, hr_i₁, mul_one]; linarith [hv_nn i₁]
      · rw [hk2]; exact hj₁_nn
      · rw [hk3]; exact hj₂_nn
    have hjb_mem_diff : jb ∈ A.through w.1 \ A.through v.1 := by
      rw [hj_eq, Finset.mem_insert, Finset.mem_singleton]
      exact hjb_cases
    have hjb_notS : jb ∉ S := by
      intro hmem
      rw [Finset.mem_insert] at hmem
      rcases hmem with rfl | hC
      · exact (Finset.mem_sdiff.mp hjb_mem_diff).2 (Finset.mem_sdiff.mp hi₂_mem).1
      · exact (Finset.mem_sdiff.mp hjb_mem_diff).2 (Finset.mem_inter.mp hC).1
    have hSu_sub : insert jb S ⊆ A.through u := by
      intro k hk
      rw [Finset.mem_insert] at hk
      rw [Arrangement.through, Finset.mem_filter]
      refine ⟨Finset.mem_univ k, ?_⟩
      rcases hk with hkj | hkS
      · rw [hkj]
        exact sub_eq_zero.mp ((mul_eq_zero.mp hjb_zero).resolve_left (hsgn_ne jb))
      · have hkv : k ∈ A.through v.1 := by
          rw [Finset.mem_insert] at hkS
          rcases hkS with rfl | hC
          · exact (Finset.mem_sdiff.mp hi₂_mem).1
          · exact (Finset.mem_inter.mp hC).1
        have hvk : inner ℝ (A.a k) v.1 = A.b k := (Finset.mem_filter.mp hkv).2
        dsimp [u]
        rw [inner_add_right, inner_smul_right, hvk, hr_orth k hkS, mul_zero, add_zero]
    have hSu_card : (insert jb S).card = d := by
      rw [Finset.card_insert_of_notMem hjb_notS, hS_card]
      omega
    have hu_through : A.through u = insert jb S :=
      simple_through_eq_of_subset hS hSu_card hSu_sub
    have hu_card : (A.through u).card = d := by rw [hu_through, hSu_card]
    let u' : A.cellVertices σ := ⟨u, hu_closed, hu_card⟩
    have hvu_inter : A.through v.1 ∩ A.through u = S := by
      ext k
      rw [Finset.mem_inter, hu_through, Finset.mem_insert]
      constructor
      · rintro ⟨hkv, rfl | hkS⟩
        · exact False.elim ((Finset.mem_sdiff.mp hjb_mem_diff).2 hkv)
        · exact hkS
      · intro hkS
        refine ⟨?_, Or.inr hkS⟩
        rw [Finset.mem_insert] at hkS
        rcases hkS with rfl | hC
        · exact (Finset.mem_sdiff.mp hi₂_mem).1
        · exact (Finset.mem_inter.mp hC).1
    have huw_inter : A.through u ∩ A.through w.1 = insert jb C := by
      ext k
      rw [Finset.mem_inter, hu_through, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | rfl | hC, hkw⟩
        · exact Or.inl rfl
        · exact False.elim ((Finset.mem_sdiff.mp hi₂_mem).2 hkw)
        · exact Or.inr hC
      · rintro (rfl | hC)
        · exact ⟨Or.inl rfl, (Finset.mem_sdiff.mp hjb_mem_diff).1⟩
        · exact ⟨Or.inr (Or.inr hC), (Finset.mem_inter.mp hC).2⟩
    have hjb_notC : jb ∉ C := fun h => (Finset.mem_sdiff.mp hjb_mem_diff).2 (Finset.mem_inter.mp h).1
    have hvu_ne : v ≠ u' := by
      intro heq
      have hval : v.1 = u := congrArg Subtype.val heq
      have ht_eq : A.through v.1 = A.through u := congrArg A.through hval
      have hmem : jb ∈ A.through v.1 := by rw [ht_eq, hu_through]; exact Finset.mem_insert_self _ _
      exact (Finset.mem_sdiff.mp hjb_mem_diff).2 hmem
    have huw_ne : u' ≠ w := by
      intro heq
      have hval : u = w.1 := congrArg Subtype.val heq
      have ht_eq : A.through u = A.through w.1 := congrArg A.through hval
      have hmem : i₂ ∈ A.through w.1 := by
        rw [← ht_eq, hu_through]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      exact (Finset.mem_sdiff.mp hi₂_mem).2 hmem
    have hadj_vu : (A.cellGraph σ).Adj v u' := by
      unfold Arrangement.cellGraph
      rw [SimpleGraph.fromRel_adj]
      refine ⟨hvu_ne, Or.inl ?_⟩
      change (A.through v.1 ∩ A.through u).card + 1 = d
      rw [hvu_inter, hS_card]
      omega
    have hadj_uw : (A.cellGraph σ).Adj u' w := by
      unfold Arrangement.cellGraph
      rw [SimpleGraph.fromRel_adj]
      refine ⟨huw_ne, Or.inl ?_⟩
      change (A.through u ∩ A.through w.1).card + 1 = d
      rw [huw_inter, Finset.card_insert_of_notMem hjb_notC, hC_card]
      omega
    exact ⟨SimpleGraph.Walk.cons hadj_vu (SimpleGraph.Walk.cons hadj_uw SimpleGraph.Walk.nil), by simp⟩

/- ### Part 3: Planar rotation and sign normalization -/

private noncomputable def rot2 (t : ℝ) : E 2 ≃ₗᵢ[ℝ] E 2 := by
  let r : ℝ := Real.sqrt (1 + t ^ 2)
  have h1t_pos : 0 < 1 + t ^ 2 := by positivity
  have hr_pos : 0 < r := Real.sqrt_pos.mpr h1t_pos
  have hr_sq : r ^ 2 = 1 + t ^ 2 := Real.sq_sqrt h1t_pos.le
  refine LinearIsometryEquiv.ofBounds
    { toFun := fun x => WithLp.toLp 2 ![(x 0 + t * x 1) / r, (-t * x 0 + x 1) / r]
      invFun := fun y => WithLp.toLp 2 ![(y 0 - t * y 1) / r, (t * y 0 + y 1) / r]
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [PiLp.add_apply] <;> ring
      map_smul' := fun c x => by
        ext i; fin_cases i <;> simp [PiLp.smul_apply] <;> ring
      left_inv := fun x => by
        ext i
        fin_cases i
        · change ((x 0 + t * x 1) / r - t * ((-t * x 0 + x 1) / r)) / r = x 0
          have h1 : ((x 0 + t * x 1) / r - t * ((-t * x 0 + x 1) / r)) / r =
              (1 + t ^ 2) * x 0 / r ^ 2 := by ring
          rw [h1, hr_sq, mul_div_cancel_left₀ _ h1t_pos.ne']
        · change (t * ((x 0 + t * x 1) / r) + (-t * x 0 + x 1) / r) / r = x 1
          have h1 : (t * ((x 0 + t * x 1) / r) + (-t * x 0 + x 1) / r) / r =
              (1 + t ^ 2) * x 1 / r ^ 2 := by ring
          rw [h1, hr_sq, mul_div_cancel_left₀ _ h1t_pos.ne']
      right_inv := fun y => by
        ext i
        fin_cases i
        · change ((y 0 - t * y 1) / r + t * ((t * y 0 + y 1) / r)) / r = y 0
          have h1 : ((y 0 - t * y 1) / r + t * ((t * y 0 + y 1) / r)) / r =
              (1 + t ^ 2) * y 0 / r ^ 2 := by ring
          rw [h1, hr_sq, mul_div_cancel_left₀ _ h1t_pos.ne']
        · change (-t * ((y 0 - t * y 1) / r) + (t * y 0 + y 1) / r) / r = y 1
          have h1 : (-t * ((y 0 - t * y 1) / r) + (t * y 0 + y 1) / r) / r =
              (1 + t ^ 2) * y 1 / r ^ 2 := by ring
          rw [h1, hr_sq, mul_div_cancel_left₀ _ h1t_pos.ne'] }
    (fun x => by
      have hsq : ‖(WithLp.toLp 2 ![(x 0 + t * x 1) / r, (-t * x 0 + x 1) / r] : E 2)‖ ^ 2 =
          ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hnum : ((x 0 + t * x 1) / r) ^ 2 + ((-t * x 0 + x 1) / r) ^ 2 =
            (1 + t ^ 2) * (x 0 ^ 2 + x 1 ^ 2) / r ^ 2 := by ring
        rw [hnum, hr_sq, mul_div_cancel_left₀ _ h1t_pos.ne']
      have h := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq.le
      simpa using h)
    (fun y => by
      have hsq : ‖(WithLp.toLp 2 ![(y 0 - t * y 1) / r, (t * y 0 + y 1) / r] : E 2)‖ ^ 2 =
          ‖y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hnum : ((y 0 - t * y 1) / r) ^ 2 + ((t * y 0 + y 1) / r) ^ 2 =
            (1 + t ^ 2) * (y 0 ^ 2 + y 1 ^ 2) / r ^ 2 := by ring
        rw [hnum, hr_sq, mul_div_cancel_left₀ _ h1t_pos.ne']
      have h := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq.le
      simpa using h)

private lemma arrangement_map_isometry {d n : ℕ} (g : E d ≃ₗᵢ[ℝ] E d) (A : Arrangement d n)
    (hS : A.Simple) :
    let A' : Arrangement d n :=
      { a := fun i => g (A.a i)
        b := A.b
        a_ne := fun i h => A.a_ne i (g.injective (by simpa using h)) }
    A'.Simple ∧
      (∀ σ, A'.IsBoundedCell σ ↔ A.IsBoundedCell σ) ∧
      (∀ σ, A'.cellDiam σ = A.cellDiam σ) := by
  intro A'
  have hthrough : ∀ x, A'.through (g x) = A.through x := by
    intro x; ext i; simp [A', Arrangement.through, g.inner_map_map]
  have hthrough_symm : ∀ y, A'.through y = A.through (g.symm y) := by
    intro y; simpa [g.apply_symm_apply] using hthrough (g.symm y)
  have hS' : A'.Simple := by
    refine ⟨?_, ?_⟩
    · intro S hcard
      obtain ⟨x, hx, huniq⟩ := hS.1 S hcard
      refine ⟨g x, ?_, fun y hy => ?_⟩
      · dsimp only; rwa [hthrough x]
      · dsimp only at hy; rw [hthrough_symm y] at hy
        simpa [g.apply_symm_apply] using congrArg g (huniq (g.symm y) hy)
    · intro y; rw [hthrough_symm y]; exact hS.2 (g.symm y)
  have hreg : ∀ σ, A'.region σ = g '' A.region σ := by
    intro σ; ext y; constructor
    · intro hy
      refine ⟨g.symm y, fun i => ?_, g.apply_symm_apply y⟩
      have hyi := hy i; dsimp [A'] at hyi
      have hinner : inner ℝ (g (A.a i)) y = inner ℝ (A.a i) (g.symm y) := by
        simpa [g.apply_symm_apply] using g.inner_map_map (A.a i) (g.symm y)
      rwa [hinner] at hyi
    · rintro ⟨x, hx, rfl⟩ i; simpa [A', g.inner_map_map] using hx i
  have hcl : ∀ σ, A'.closedRegion σ = g '' A.closedRegion σ := by
    intro σ; ext y; constructor
    · intro hy
      refine ⟨g.symm y, fun i => ?_, g.apply_symm_apply y⟩
      have hyi := hy i; dsimp [A'] at hyi
      have hinner : inner ℝ (g (A.a i)) y = inner ℝ (A.a i) (g.symm y) := by
        simpa [g.apply_symm_apply] using g.inner_map_map (A.a i) (g.symm y)
      rwa [hinner] at hyi
    · rintro ⟨x, hx, rfl⟩ i; simpa [A', g.inner_map_map] using hx i
  have hbdd : ∀ σ, A'.IsBoundedCell σ ↔ A.IsBoundedCell σ := by
    intro σ; unfold Arrangement.IsBoundedCell; rw [hreg σ]; constructor
    · rintro ⟨hne, hB⟩
      refine ⟨hne.of_image, ?_⟩
      rw [Metric.isBounded_iff_subset_closedBall 0] at hB ⊢
      obtain ⟨R, hR⟩ := hB
      refine ⟨R, fun x hx => ?_⟩
      simpa [Metric.mem_closedBall, dist_zero_right] using hR ⟨x, hx, rfl⟩
    · rintro ⟨hne, hB⟩
      refine ⟨hne.image _, ?_⟩
      rw [Metric.isBounded_iff_subset_closedBall 0] at hB ⊢
      obtain ⟨R, hR⟩ := hB
      refine ⟨R, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
  have hdiam : ∀ σ, A'.cellDiam σ = A.cellDiam σ := by
    intro σ; unfold Arrangement.cellDiam; symm; apply diam_eq_of_iso
    let e : A.cellVertices σ ≃ A'.cellVertices σ :=
      { toFun := fun x => ⟨g x.1, by rw [hcl σ]; exact ⟨x.1, x.2.1, rfl⟩,
          by rw [hthrough]; exact x.2.2⟩
        invFun := fun y => ⟨g.symm y.1, by
          have hy := y.2.1; rw [hcl σ] at hy
          obtain ⟨x, hx, hgx⟩ := hy; rwa [← hgx, g.symm_apply_apply],
          by rw [← hthrough_symm]; exact y.2.2⟩
        left_inv := fun x => Subtype.ext (g.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (g.apply_symm_apply y.1) }
    refine { toEquiv := e, map_rel_iff' := ?_ }
    intro x y; unfold Arrangement.cellGraph
    simp only [SimpleGraph.fromRel_adj]
    have hth_e : ∀ z : A.cellVertices σ, A'.through (e z).1 = A.through z.1 := fun z => hthrough z.1
    rw [hth_e x, hth_e y, ne_eq, ne_eq, e.injective.eq_iff]
  exact ⟨hS', hbdd, hdiam⟩

private lemma arrangement_flip_signs {d n : ℕ} (A : Arrangement d n) (hS : A.Simple)
    (flip : Fin n → Bool) :
    let A' : Arrangement d n :=
      { a := fun i => if flip i then -A.a i else A.a i
        b := fun i => if flip i then -A.b i else A.b i
        a_ne := fun i => by split_ifs; exact neg_ne_zero.mpr (A.a_ne i); exact A.a_ne i }
    A'.Simple ∧
      (∑ σ ∈ Finset.univ.filter A'.IsBoundedCell, A'.cellDiam σ) =
        (∑ σ ∈ Finset.univ.filter A.IsBoundedCell, A.cellDiam σ) ∧
      (Finset.univ.filter A'.IsBoundedCell).card = (Finset.univ.filter A.IsBoundedCell).card := by
  intro A'
  have hthrough : ∀ x, A'.through x = A.through x := by
    intro x; ext i
    simp only [A', Arrangement.through, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs; rw [inner_neg_left, neg_inj]; rfl
  have hS' : A'.Simple :=
    ⟨fun S hcard => by simpa only [hthrough] using hS.1 S hcard,
     fun x => by rw [hthrough]; exact hS.2 x⟩
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun σ i => xor (flip i) (σ i)
      invFun := fun σ i => xor (flip i) (σ i)
      left_inv := fun σ => by ext i; dsimp; cases flip i <;> cases σ i <;> rfl
      right_inv := fun σ => by ext i; dsimp; cases flip i <;> cases σ i <;> rfl }
  have hreg : ∀ σ, A'.region (e σ) = A.region σ := by
    intro σ; ext x; apply forall_congr'; intro i; dsimp [A', e]
    by_cases hfi : flip i = true
    · simp only [hfi, ↓reduceIte, Bool.true_xor]
      cases σ i <;> simp [inner_neg_left]
    · have hf : flip i = false := Bool.eq_false_iff.mpr hfi
      simp only [hf, Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
  have hcl : ∀ σ, A'.closedRegion (e σ) = A.closedRegion σ := by
    intro σ; ext x; apply forall_congr'; intro i; dsimp [A', e]
    by_cases hfi : flip i = true
    · simp only [hfi, ↓reduceIte, Bool.true_xor]
      cases σ i <;> simp [inner_neg_left]
    · have hf : flip i = false := Bool.eq_false_iff.mpr hfi
      simp only [hf, Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
  have hbdd : ∀ σ, A'.IsBoundedCell (e σ) ↔ A.IsBoundedCell σ := fun σ => by
    unfold Arrangement.IsBoundedCell; rw [hreg σ]
  have hdiam : ∀ σ, A'.cellDiam (e σ) = A.cellDiam σ := by
    intro σ; unfold Arrangement.cellDiam; symm; apply diam_eq_of_iso
    let ev : A.cellVertices σ ≃ A'.cellVertices (e σ) :=
      { toFun := fun x => ⟨x.1, by rw [hcl σ]; exact x.2.1, by rw [hthrough]; exact x.2.2⟩
        invFun := fun y => ⟨y.1, by rw [← hcl σ]; exact y.2.1, by rw [← hthrough]; exact y.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine { toEquiv := ev, map_rel_iff' := ?_ }
    intro x y; unfold Arrangement.cellGraph
    simp only [SimpleGraph.fromRel_adj]
    have hth_e : ∀ z : A.cellVertices σ, A'.through (ev z).1 = A.through z.1 := fun z => hthrough z.1
    rw [hth_e x, hth_e y, ne_eq, ne_eq, ev.injective.eq_iff]
  refine ⟨hS', ?_, ?_⟩
  · symm
    refine Finset.sum_bij (fun σ _ => e σ) ?_ ?_ ?_ ?_
    · intro σ hσ; rw [Finset.mem_filter] at hσ ⊢; exact ⟨Finset.mem_univ _, (hbdd σ).mpr hσ.2⟩
    · intro _ _ _ _ h; exact e.injective h
    · intro τ hτ; rw [Finset.mem_filter] at hτ
      refine ⟨e.symm τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply τ⟩
      rw [← hbdd, e.apply_symm_apply]; exact hτ.2
    · intro σ _; exact (hdiam σ).symm
  · symm
    refine Finset.card_bij (fun σ _ => e σ) ?_ ?_ ?_
    · intro σ hσ; rw [Finset.mem_filter] at hσ ⊢; exact ⟨Finset.mem_univ _, (hbdd σ).mpr hσ.2⟩
    · intro _ _ _ _ h; exact e.injective h
    · intro τ hτ; rw [Finset.mem_filter] at hτ
      refine ⟨e.symm τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply τ⟩
      rw [← hbdd, e.apply_symm_apply]; exact hτ.2

private lemma exists_normalized_planar {n : ℕ} (A : Arrangement 2 n) (hS : A.Simple) :
    ∃ A' : Arrangement 2 n,
      A'.Simple ∧
      (∀ i : Fin n, 0 < A'.a i 1) ∧
      (∀ u v : E 2, (A'.through u).card = 2 → (A'.through v).card = 2 → u ≠ v → u 0 ≠ v 0) ∧
      (∑ σ ∈ Finset.univ.filter A'.IsBoundedCell, A'.cellDiam σ) =
        (∑ σ ∈ Finset.univ.filter A.IsBoundedCell, A.cellDiam σ) ∧
      (Finset.univ.filter A'.IsBoundedCell).card = (Finset.univ.filter A.IsBoundedCell).card := by
  let pairs : Finset (Finset (Fin n)) := Finset.univ.filter fun S => S.card = 2
  let pt : pairs → E 2 := fun S => (hS.1 S.1 (Finset.mem_filter.mp S.2).2).choose
  let bad1 : Finset ℝ := Finset.univ.image fun i : Fin n => A.a i 1 / A.a i 0
  let bad2 : Finset ℝ := (Finset.univ.product Finset.univ).image fun p : pairs × pairs =>
    -((pt p.1 0 - pt p.2 0) / (pt p.1 1 - pt p.2 1))
  obtain ⟨t, ht_not⟩ := Infinite.exists_notMem_finset (bad1 ∪ bad2)
  have ht1 : t ∉ bad1 := fun h => ht_not (Finset.mem_union_left _ h)
  have ht2 : t ∉ bad2 := fun h => ht_not (Finset.mem_union_right _ h)
  let g := rot2 t
  let r := Real.sqrt (1 + t ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hgx0 : ∀ x : E 2, g x 0 = (x 0 + t * x 1) / r := fun _ => rfl
  have hgx1 : ∀ x : E 2, g x 1 = (-t * x 0 + x 1) / r := fun _ => rfl
  obtain ⟨hS1, hbdd1, hdiam1⟩ := arrangement_map_isometry g A hS
  let A₁ : Arrangement 2 n :=
    { a := fun i => g (A.a i)
      b := A.b
      a_ne := fun i h => A.a_ne i (g.injective (by simpa using h)) }
  have ha1_ne : ∀ i : Fin n, A₁.a i 1 ≠ 0 := by
    intro i h0
    have hnum : -t * A.a i 0 + A.a i 1 = 0 := by
      have : (-t * A.a i 0 + A.a i 1) / r = 0 := h0
      exact (div_eq_zero_iff.mp this).resolve_right hr_pos.ne'
    by_cases h00 : A.a i 0 = 0
    · have h01 : A.a i 1 = 0 := by rw [h00, mul_zero, zero_add] at hnum; exact hnum
      apply A.a_ne i; ext k; fin_cases k <;> simp [h00, h01]
    · apply ht1
      refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
      field_simp [h00]; linarith
  have hx_inj : ∀ u v : E 2, (A₁.through u).card = 2 → (A₁.through v).card = 2 →
      u ≠ v → u 0 ≠ v 0 := by
    intro u v hu hv huv h0eq
    have htu : A.through (g.symm u) = A₁.through u := by
      ext i; simp only [A₁, Arrangement.through, Finset.mem_filter, Finset.mem_univ, true_and]
      have : inner ℝ (g (A.a i)) u = inner ℝ (A.a i) (g.symm u) := by
        simpa [g.apply_symm_apply] using g.inner_map_map (A.a i) (g.symm u)
      rw [this]
    have htv : A.through (g.symm v) = A₁.through v := by
      ext i; simp only [A₁, Arrangement.through, Finset.mem_filter, Finset.mem_univ, true_and]
      have : inner ℝ (g (A.a i)) v = inner ℝ (A.a i) (g.symm v) := by
        simpa [g.apply_symm_apply] using g.inner_map_map (A.a i) (g.symm v)
      rw [this]
    let p₁ : pairs := ⟨A.through (g.symm u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [htu]; exact hu⟩⟩
    let p₂ : pairs := ⟨A.through (g.symm v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [htv]; exact hv⟩⟩
    have hpt1 : pt p₁ = g.symm u :=
      ((hS.1 p₁.1 (Finset.mem_filter.mp p₁.2).2).choose_spec.2 (g.symm u) (Finset.Subset.refl _)).symm
    have hpt2 : pt p₂ = g.symm v :=
      ((hS.1 p₂.1 (Finset.mem_filter.mp p₂.2).2).choose_spec.2 (g.symm v) (Finset.Subset.refl _)).symm
    have hdiff_eq : ((pt p₁) 0 - (pt p₂) 0) + t * ((pt p₁) 1 - (pt p₂) 1) = 0 := by
      have hu0 : u 0 = ((pt p₁) 0 + t * (pt p₁) 1) / r := by
        have := hgx0 (g.symm u); rwa [g.apply_symm_apply, ← hpt1] at this
      have hv0 : v 0 = ((pt p₂) 0 + t * (pt p₂) 1) / r := by
        have := hgx0 (g.symm v); rwa [g.apply_symm_apply, ← hpt2] at this
      rw [hu0, hv0] at h0eq
      have := (div_left_inj' hr_pos.ne').mp h0eq
      linarith
    by_cases h1eq : pt p₁ 1 = pt p₂ 1
    · have h0eq' : pt p₁ 0 = pt p₂ 0 := by rw [h1eq, sub_self, mul_zero, add_zero] at hdiff_eq; linarith
      have hpt_eq : pt p₁ = pt p₂ := by ext k; fin_cases k <;> assumption
      rw [hpt1, hpt2] at hpt_eq
      exact huv (g.symm.injective hpt_eq)
    · apply ht2
      refine Finset.mem_image.mpr ⟨(p₁, p₂), Finset.mem_univ _, ?_⟩
      have hsub_ne : pt p₁ 1 - pt p₂ 1 ≠ 0 := sub_ne_zero.mpr h1eq
      field_simp [hsub_ne]; linarith
  let flip : Fin n → Bool := fun i => decide (A₁.a i 1 < 0)
  obtain ⟨hS2, hsum2, hcard2⟩ := arrangement_flip_signs A₁ hS1 flip
  let A₂ : Arrangement 2 n :=
    { a := fun i => if flip i then -A₁.a i else A₁.a i
      b := fun i => if flip i then -A₁.b i else A₁.b i
      a_ne := fun i => by split_ifs; exact neg_ne_zero.mpr (A₁.a_ne i); exact A₁.a_ne i }
  have hsum1 : (∑ σ ∈ Finset.univ.filter A₁.IsBoundedCell, A₁.cellDiam σ) =
      (∑ σ ∈ Finset.univ.filter A.IsBoundedCell, A.cellDiam σ) := by
    have hfilt : Finset.univ.filter A₁.IsBoundedCell = Finset.univ.filter A.IsBoundedCell := by
      ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hbdd1 σ
    rw [hfilt]; exact Finset.sum_congr rfl fun σ _ => hdiam1 σ
  have hcard1 : (Finset.univ.filter A₁.IsBoundedCell).card =
      (Finset.univ.filter A.IsBoundedCell).card := by
    congr 1; ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hbdd1 σ
  refine ⟨A₂, hS2, ?_, ?_, hsum2.trans hsum1, hcard2.trans hcard1⟩
  · intro i; dsimp [A₂, flip]
    by_cases hneg : A₁.a i 1 < 0
    · simp only [decide_eq_true hneg, ↓reduceIte, PiLp.neg_apply]; linarith
    · simp only [decide_eq_false hneg, Bool.false_eq_true, ↓reduceIte]
      exact lt_of_le_of_ne (le_of_not_gt hneg) (ha1_ne i).symm
  · intro u v hu hv huv
    have hth : ∀ x, A₂.through x = A₁.through x := by
      intro x; ext i
      simp only [A₂, Arrangement.through, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs; rw [inner_neg_left, neg_inj]; rfl
    rw [hth] at hu hv; exact hx_inj u v hu hv huv

/- ### Part 4: Modular structure for normalized planar line arrangements -/

private structure PlanarNorm (n : ℕ) where
  hn : 3 ≤ n
  A : Arrangement 2 n
  hS : A.Simple
  ha_pos : ∀ i : Fin n, 0 < A.a i 1
  hx_inj : ∀ u v : E 2, (A.through u).card = 2 → (A.through v).card = 2 → u ≠ v → u 0 ≠ v 0

namespace PlanarNorm

variable {n : ℕ} (P : PlanarNorm n)

private noncomputable def m (i : Fin n) : ℝ := -(P.A.a i 0) / P.A.a i 1
private noncomputable def c (i : Fin n) : ℝ := P.A.b i / P.A.a i 1
private noncomputable def line (i : Fin n) (x : ℝ) : ℝ := P.m i * x + P.c i

private lemma inner_eq (i : Fin n) (p : E 2) :
    inner ℝ (P.A.a i) p - P.A.b i = P.A.a i 1 * (p 1 - P.line i (p 0)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, line, m, c]
  have hpos := (P.ha_pos i).ne'
  field_simp [hpos]; ring

private lemma mem_through_iff (i : Fin n) (p : E 2) :
    i ∈ P.A.through p ↔ p 1 = P.line i (p 0) := by
  rw [Arrangement.through, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  rw [← sub_eq_zero, P.inner_eq, mul_eq_zero]
  exact ⟨fun h => sub_eq_zero.mp (h.resolve_left (P.ha_pos i).ne'),
    fun h => Or.inr (sub_eq_zero.mpr h)⟩

private lemma mem_region_iff (σ : Fin n → Bool) (p : E 2) :
    p ∈ P.A.region σ ↔ ∀ i, if σ i then P.line i (p 0) < p 1 else p 1 < P.line i (p 0) := by
  apply forall_congr'; intro i
  have h1 : P.A.b i < inner ℝ (P.A.a i) p ↔ P.line i (p 0) < p 1 := by
    rw [← sub_pos, P.inner_eq, mul_pos_iff_of_pos_left (P.ha_pos i), sub_pos]
  have h2 : inner ℝ (P.A.a i) p < P.A.b i ↔ p 1 < P.line i (p 0) := by
    rw [← sub_neg, P.inner_eq, mul_neg_iff, sub_neg, sub_pos]
    have hp := P.ha_pos i
    exact ⟨by rintro (⟨_, h⟩ | ⟨h, _⟩); exact h; linarith, fun h => Or.inl ⟨hp, h⟩⟩
  cases σ i <;> simp [h1, h2]

private lemma mem_closed_iff (σ : Fin n → Bool) (p : E 2) :
    p ∈ P.A.closedRegion σ ↔ ∀ i, if σ i then P.line i (p 0) ≤ p 1 else p 1 ≤ P.line i (p 0) := by
  apply forall_congr'; intro i
  have h1 : P.A.b i ≤ inner ℝ (P.A.a i) p ↔ P.line i (p 0) ≤ p 1 := by
    rw [← sub_nonneg, P.inner_eq, mul_nonneg_iff_of_pos_left (P.ha_pos i), sub_nonneg]
  have h2 : inner ℝ (P.A.a i) p ≤ P.A.b i ↔ p 1 ≤ P.line i (p 0) := by
    rw [← sub_nonpos, P.inner_eq, mul_nonpos_iff, sub_nonpos, sub_nonneg]
    have hp := P.ha_pos i
    exact ⟨by rintro (⟨_, h⟩ | ⟨h, _⟩); exact h; linarith, fun h => Or.inl ⟨hp.le, h⟩⟩
  cases σ i <;> simp [h1, h2]

private lemma m_inj : Function.Injective P.m := by
  intro i j hij; by_contra hne
  obtain ⟨p, hp, huniq⟩ := P.hS.1 {i, j} (Finset.card_pair hne)
  have hpi : p 1 = P.line i (p 0) := (P.mem_through_iff i p).mp (hp (by simp))
  have hpj : p 1 = P.line j (p 0) := (P.mem_through_iff j p).mp (hp (by simp))
  have hc_eq : P.c i = P.c j := by dsimp [line] at hpi hpj; rw [hij] at hpi; linarith
  let q : E 2 := WithLp.toLp 2 ![p 0 + 1, P.line i (p 0 + 1)]
  have hq_sub : ({i, j} : Finset (Fin n)) ⊆ P.A.through q := by
    intro k hk; rw [Finset.mem_insert, Finset.mem_singleton] at hk; rw [P.mem_through_iff]
    rcases hk with hk1 | hk2
    · rw [hk1]; rfl
    · rw [hk2]; change P.line i (p 0 + 1) = P.line j (p 0 + 1); dsimp [line]; rw [hij, hc_eq]
  have h0 : q 0 = p 0 := congrArg (fun z : E 2 => z 0) (huniq q hq_sub)
  change p 0 + 1 = p 0 at h0; linarith

private noncomputable def pt (i j : Fin n) : E 2 :=
  WithLp.toLp 2 ![(P.c j - P.c i) / (P.m i - P.m j), P.line i ((P.c j - P.c i) / (P.m i - P.m j))]

private lemma pt_on_i (i j : Fin n) : i ∈ P.A.through (P.pt i j) := by
  rw [P.mem_through_iff]; rfl

private lemma pt_on_j {i j : Fin n} (hne : i ≠ j) : j ∈ P.A.through (P.pt i j) := by
  rw [P.mem_through_iff]
  have hmdiff : P.m i - P.m j ≠ 0 := sub_ne_zero.mpr (fun h => hne (P.m_inj h))
  change P.line i ((P.c j - P.c i) / (P.m i - P.m j)) = P.line j ((P.c j - P.c i) / (P.m i - P.m j))
  dsimp [line]; field_simp [hmdiff]; ring

private lemma pt_through {i j : Fin n} (hne : i ≠ j) : P.A.through (P.pt i j) = {i, j} := by
  apply simple_through_eq_of_subset P.hS (Finset.card_pair hne)
  intro k hk; rw [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with hk1 | hk2
  · rw [hk1]; exact P.pt_on_i i j
  · rw [hk2]; exact P.pt_on_j hne

private lemma pt_card {i j : Fin n} (hne : i ≠ j) : (P.A.through (P.pt i j)).card = 2 := by
  rw [P.pt_through hne, Finset.card_pair hne]

private lemma pt_symm {i j : Fin n} (hne : i ≠ j) : P.pt i j = P.pt j i := by
  apply simple_through_inj P.hS (P.pt_card hne)
  rw [P.pt_through hne, P.pt_through hne.symm, Finset.pair_comm]

private lemma line_sub {i j : Fin n} (hne : i ≠ j) (x : ℝ) :
    P.line i x - P.line j x = (P.m i - P.m j) * (x - (P.pt i j) 0) := by
  have hmdiff : P.m i - P.m j ≠ 0 := sub_ne_zero.mpr (fun h => hne (P.m_inj h))
  change (P.m i * x + P.c i) - (P.m j * x + P.c j) =
    (P.m i - P.m j) * (x - (P.c j - P.c i) / (P.m i - P.m j))
  field_simp [hmdiff]; ring

private noncomputable def Pairs : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => P.m p.1 < P.m p.2

private lemma pair_ne {p : Fin n × Fin n} (hp : p ∈ P.Pairs) : p.1 ≠ p.2 := fun h =>
  lt_irrefl _ (h ▸ (Finset.mem_filter.mp hp).2)

private lemma pair_lt {p : Fin n × Fin n} (hp : p ∈ P.Pairs) : P.m p.1 < P.m p.2 :=
  (Finset.mem_filter.mp hp).2

private lemma pairs_card : 2 * P.Pairs.card = n * (n - 1) := by
  let Off : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 ≠ p.2
  let Pairs' : Finset (Fin n × Fin n) := Finset.univ.filter fun p => P.m p.2 < P.m p.1
  have hdisj : Disjoint P.Pairs Pairs' := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have hlt1 := (Finset.mem_filter.mp h1).2; have hlt2 := (Finset.mem_filter.mp h2).2; linarith
  have hunion : P.Pairs ∪ Pairs' = Off := by
    ext p; simp only [Pairs, Pairs', Off, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by rintro (h | h) heq <;> rw [heq] at h <;> exact lt_irrefl _ h,
      fun hne => lt_or_gt_of_ne fun h => hne (P.m_inj h)⟩
  have hswap : Pairs'.card = P.Pairs.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp; simpa [Pairs, Pairs'] using hp
    · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq; exact ⟨(q.2, q.1), by simpa [Pairs, Pairs'] using hq, rfl⟩
  have hOff_card : Off.card + n = n * n := by
    let Diag : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 = p.2
    have hd : Disjoint Off Diag := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hu : Off ∪ Diag = Finset.univ := by
      ext p; simp only [Off, Diag, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      simp [ne_or_eq]
    have hDiag : Diag.card = n := by
      calc Diag.card = (Finset.univ.image fun i : Fin n => (i, i)).card := by
            congr 1; ext ⟨a, b⟩; simp [Diag, eq_comm]
        _ = n := by rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h),
                      Finset.card_univ, Fintype.card_fin]
    have htot := Finset.card_union_of_disjoint hd
    rw [hu, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hDiag] at htot
    omega
  have h1 := Finset.card_union_of_disjoint hdisj
  rw [hunion, hswap] at h1
  have hmul : n * (n - 1) + n = n * n := by
    cases n with
    | zero => simp
    | succ k => simp [Nat.mul_succ]
  omega

private lemma pairs_nonempty : P.Pairs.Nonempty := by
  have h := P.pairs_card; have hn := P.hn
  have hge : 2 ≤ n * (n - 1) := by
    have h1 : 3 ≤ n := hn
    have h2 : 2 ≤ n - 1 := by omega
    exact le_trans (by norm_num : 2 ≤ 3 * 2) (Nat.mul_le_mul h1 h2)
  exact Finset.card_pos.mp (by omega)

private lemma pt_inj_pairs {p₁ p₂ : Fin n × Fin n} (h₁ : p₁ ∈ P.Pairs) (h₂ : p₂ ∈ P.Pairs)
    (heq : P.pt p₁.1 p₁.2 = P.pt p₂.1 p₂.2) : p₁ = p₂ := by
  have hth : P.A.through (P.pt p₁.1 p₁.2) = P.A.through (P.pt p₂.1 p₂.2) := congrArg P.A.through heq
  rw [P.pt_through (P.pair_ne h₁), P.pt_through (P.pair_ne h₂)] at hth
  have h1m := P.pair_lt h₁; have h2m := P.pair_lt h₂
  have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := by rw [← hth]; simp
  have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := by rw [← hth]; simp
  rw [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
  rcases hm1 with h11 | h12 <;> rcases hm2 with h21 | h22
  · exfalso; rw [h11, h21] at h1m; exact lt_irrefl _ h1m
  · exact Prod.ext h11 h22
  · exfalso; rw [h12, h21] at h1m; linarith
  · exfalso; rw [h12, h22] at h1m; exact lt_irrefl _ h1m

private lemma vertex_mem_pairs {v : E 2} (hv : (P.A.through v).card = 2) :
    ∃ p ∈ P.Pairs, v = P.pt p.1 p.2 := by
  obtain ⟨i, j, hij, hth⟩ := Finset.card_eq_two.mp hv
  rcases lt_or_gt_of_ne (fun h => hij (P.m_inj h)) with hlt | hgt
  · have hp : (i, j) ∈ P.Pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    refine ⟨(i, j), hp, simple_through_inj P.hS hv ?_⟩
    rw [hth, P.pt_through hij]
  · have hp : (j, i) ∈ P.Pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
    refine ⟨(j, i), hp, simple_through_inj P.hS hv ?_⟩
    rw [hth, P.pt_through hij.symm, Finset.pair_comm]

private noncomputable def xSet : Finset ℝ := P.Pairs.image fun p => (P.pt p.1 p.2) 0
private noncomputable def xL : ℝ := P.xSet.min' (P.pairs_nonempty.image _) - 1
private noncomputable def xR : ℝ := P.xSet.max' (P.pairs_nonempty.image _) + 1

private lemma xL_lt {i j : Fin n} (hne : i ≠ j) : P.xL < (P.pt i j) 0 := by
  rcases lt_or_gt_of_ne (fun h => hne (P.m_inj h)) with hlt | hgt
  · have hmem : (P.pt i j) 0 ∈ P.xSet :=
      Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    have := Finset.min'_le P.xSet _ hmem; dsimp [xL]; linarith
  · have hmem : (P.pt j i) 0 ∈ P.xSet :=
      Finset.mem_image.mpr ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, rfl⟩
    have := Finset.min'_le P.xSet _ hmem; rw [P.pt_symm hne]; dsimp [xL]; linarith

private lemma xR_gt {i j : Fin n} (hne : i ≠ j) : (P.pt i j) 0 < P.xR := by
  rcases lt_or_gt_of_ne (fun h => hne (P.m_inj h)) with hlt | hgt
  · have hmem : (P.pt i j) 0 ∈ P.xSet :=
      Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    have := Finset.le_max' P.xSet _ hmem; dsimp [xR]; linarith
  · have hmem : (P.pt j i) 0 ∈ P.xSet :=
      Finset.mem_image.mpr ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, rfl⟩
    have := Finset.le_max' P.xSet _ hmem; rw [P.pt_symm hne]; dsimp [xR]; linarith

private lemma order_left {x : ℝ} (hx : x ≤ P.xL) {i j : Fin n} (hij : P.m i < P.m j) :
    P.line j x < P.line i x := by
  have hne : i ≠ j := fun h => lt_irrefl _ (h ▸ hij)
  have hsub := P.line_sub hne x
  have hlt := lt_of_le_of_lt hx (P.xL_lt hne)
  nlinarith

private lemma order_right {x : ℝ} (hx : P.xR ≤ x) {i j : Fin n} (hij : P.m i < P.m j) :
    P.line i x < P.line j x := by
  have hne : i ≠ j := fun h => lt_irrefl _ (h ▸ hij)
  have hsub := P.line_sub hne x
  have hgt := lt_of_lt_of_le (P.xR_gt hne) hx
  nlinarith

private lemma rank_bij (s : Fin n → ℝ) (hs : Function.Injective s)
    (r : ℕ) (hr : r < n) : ∃! i : Fin n, (Finset.univ.filter fun j => s j < s i).card = r := by
  let e : Fin n ≃o Finset.univ.image s :=
    (Finset.univ.image s).orderIsoOfFin (by
      rw [Finset.card_image_of_injective _ hs, Finset.card_univ, Fintype.card_fin])
  obtain ⟨i, -, hi_eq⟩ := Finset.mem_image.mp (e ⟨r, hr⟩).2
  have hcard_i : (Finset.univ.filter fun j => s j < s i).card = r := by
    have hfilt : (Finset.univ.filter fun j => s j < s i).image s =
        (Finset.univ.filter fun a : Fin n => a.1 < r).image (fun a => (e a).1) := by
      ext y; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩
        have hmem : s j ∈ Finset.univ.image s := Finset.mem_image_of_mem s (Finset.mem_univ j)
        refine ⟨e.symm ⟨s j, hmem⟩, ?_, by simp⟩
        have hlt_sub : (⟨s j, hmem⟩ : ↥(Finset.univ.image s)) < e ⟨r, hr⟩ := by
          change s j < (e ⟨r, hr⟩).1
          rw [← hi_eq]; exact hj
        have hlt_fin : e.symm ⟨s j, hmem⟩ < ⟨r, hr⟩ := by
          rw [← e.lt_iff_lt, e.apply_symm_apply]; exact hlt_sub
        exact hlt_fin
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨j, -, hj_eq⟩ := Finset.mem_image.mp (e a).2
        refine ⟨j, ?_, hj_eq⟩
        have ha' : a < ⟨r, hr⟩ := ha
        have hlt : (e a).1 < (e ⟨r, hr⟩).1 := Subtype.mk_lt_mk.mp (e.strictMono ha')
        rw [← hj_eq, ← hi_eq] at hlt; exact hlt
    have hcard := congrArg Finset.card hfilt
    rw [Finset.card_image_of_injective _ hs,
      Finset.card_image_of_injective _ (fun a b h => e.injective (Subtype.ext h))] at hcard
    rw [hcard]
    calc (Finset.univ.filter fun a : Fin n => a.1 < r).card
        = ((Finset.range r).attach.image fun k => (⟨k.1, (Finset.mem_range.mp k.2).trans hr⟩ : Fin n)).card := by
          congr 1; ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists]
          exact ⟨fun h => ⟨a.1, Finset.mem_range.mpr h, rfl⟩,
            by rintro ⟨k, hk, rfl⟩; exact Finset.mem_range.mp hk⟩
      _ = r := by
          rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
            Finset.card_attach, Finset.card_range]
  refine ⟨i, hcard_i, fun j hj => ?_⟩
  by_contra hji
  rcases lt_or_gt_of_ne (fun h => hji (hs h)) with hlt | hgt
  · have hsub : (Finset.univ.filter fun x => s x < s j) ⊂ (Finset.univ.filter fun x => s x < s i) := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩
      · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.trans hlt⟩
    have := Finset.card_lt_card hsub; omega
  · have hsub : (Finset.univ.filter fun x => s x < s i) ⊂ (Finset.univ.filter fun x => s x < s j) := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩
      · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.trans hgt⟩
    have := Finset.card_lt_card hsub; omega

private noncomputable def LCell (k : Fin (n + 1)) (i : Fin n) : Bool :=
  decide ((Finset.univ.filter fun j => P.m i < P.m j).card < k.1)

private noncomputable def RCell (k : Fin (n + 1)) (i : Fin n) : Bool :=
  decide ((Finset.univ.filter fun j => P.m j < P.m i).card < k.1)

private lemma mem_left_eq_LCell {σ : Fin n → Bool} {p : E 2}
    (hp : p ∈ P.A.region σ) (hx : p 0 ≤ P.xL) : ∃ k : Fin (n + 1), σ = P.LCell k := by
  rw [P.mem_region_iff] at hp
  let S_below : Finset (Fin n) := Finset.univ.filter fun i => σ i = true
  have hk_lt : S_below.card < n + 1 :=
    Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by rw [Fintype.card_fin]))
  refine ⟨⟨S_below.card, hk_lt⟩, ?_⟩
  funext i; dsimp [LCell]
  by_cases hσi : σ i = true
  · rw [hσi]; symm; rw [decide_eq_true_eq]
    have hsub : (Finset.univ.filter fun j => P.m i < P.m j) ⊂ S_below := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσi⟩, fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩
      · intro j hj
        have hlj_lt_li := P.order_left hx (Finset.mem_filter.mp hj).2
        have hli_lt_p : P.line i (p 0) < p 1 := by simpa [hσi] using hp i
        have hσj : σ j = true := by
          by_contra hf; have hfalse := Bool.eq_false_iff.mpr hf
          have hp_lt_lj : p 1 < P.line j (p 0) := by simpa [hfalse] using hp j
          linarith
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσj⟩
    exact Finset.card_lt_card hsub
  · have hfalse := Bool.eq_false_iff.mpr hσi
    rw [hfalse]; symm; rw [decide_eq_false_iff_not, not_lt]
    have hsub : S_below ⊆ Finset.univ.filter fun j => P.m i < P.m j := by
      intro j hj
      have hσj : σ j = true := (Finset.mem_filter.mp hj).2
      have hlj_lt_p : P.line j (p 0) < p 1 := by simpa [hσj] using hp j
      have hp_lt_li : p 1 < P.line i (p 0) := by simpa [hfalse] using hp i
      have hne : i ≠ j := fun h => by rw [h, hσj] at hfalse; exact Bool.noConfusion hfalse
      rcases lt_or_gt_of_ne (fun h => hne (P.m_inj h)) with hlt | hgt
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      · exfalso; have := P.order_left hx hgt; linarith
    exact Finset.card_le_card hsub

private lemma LCell_not_bdd (k : Fin (n + 1)) : ¬ P.A.IsBoundedCell (P.LCell k) := by
  intro hB
  obtain ⟨R, hR⟩ := hB.2.exists_norm_le
  let x : ℝ := min P.xL (-(max R 0 + 1))
  have hxL' : x ≤ P.xL := min_le_left _ _
  have hx_neg : x ≤ -(max R 0 + 1) := min_le_right _ _
  have hex_y : ∃ y : ℝ, ∀ i : Fin n, if P.LCell k i then P.line i x < y else y < P.line i x := by
    let S_lo := Finset.univ.filter fun i => P.LCell k i = true
    let S_hi := Finset.univ.filter fun i => P.LCell k i = false
    by_cases hlo : S_lo.Nonempty
    · by_cases hhi : S_hi.Nonempty
      · let Y_lo := S_lo.image fun i => P.line i x
        let Y_hi := S_hi.image fun i => P.line i x
        let y_lo := Y_lo.max' (hlo.image _)
        let y_hi := Y_hi.min' (hhi.image _)
        have hlt_y : y_lo < y_hi := by
          obtain ⟨i, hi, hyl⟩ := Finset.mem_image.mp (Finset.max'_mem Y_lo (hlo.image _))
          obtain ⟨j, hj, hyh⟩ := Finset.mem_image.mp (Finset.min'_mem Y_hi (hhi.image _))
          dsimp only [y_lo, y_hi]; rw [← hyl, ← hyh]
          have hi' : (Finset.univ.filter fun r => P.m i < P.m r).card < k.1 := by
            simpa [LCell] using (Finset.mem_filter.mp hi).2
          have hj' : ¬ (Finset.univ.filter fun r => P.m j < P.m r).card < k.1 := by
            simpa [LCell] using (Finset.mem_filter.mp hj).2
          have hmj_lt_mi : P.m j < P.m i := by
            by_contra hnot
            have hsub : (Finset.univ.filter fun r => P.m j < P.m r) ⊆
                (Finset.univ.filter fun r => P.m i < P.m r) := fun r hr =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt (le_of_not_gt hnot) (Finset.mem_filter.mp hr).2⟩
            have := Finset.card_le_card hsub; omega
          exact P.order_left hxL' hmj_lt_mi
        refine ⟨(y_lo + y_hi) / 2, fun i => ?_⟩
        cases hσi : P.LCell k i
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hle : y_hi ≤ P.line i x := Finset.min'_le Y_hi _ (Finset.mem_image.mpr
            ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσi⟩, rfl⟩)
          linarith
        · simp only [↓reduceIte]
          have hle : P.line i x ≤ y_lo := Finset.le_max' Y_lo _ (Finset.mem_image.mpr
            ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσi⟩, rfl⟩)
          linarith
      · let Y_lo := S_lo.image fun i => P.line i x
        let y_lo := Y_lo.max' (hlo.image _)
        refine ⟨y_lo + 1, fun i => ?_⟩
        have hσi : P.LCell k i = true := by
          by_contra hf; exact hhi ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hf⟩⟩
        simp only [hσi, ↓reduceIte]
        have hle : P.line i x ≤ y_lo := Finset.le_max' Y_lo _ (Finset.mem_image.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσi⟩, rfl⟩)
        linarith
    · have hhi : S_hi.Nonempty := by
        refine ⟨⟨0, by have := P.hn; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        by_contra hf; exact hlo ⟨⟨0, by have := P.hn; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false hf⟩⟩
      let Y_hi := S_hi.image fun i => P.line i x
      let y_hi := Y_hi.min' (hhi.image _)
      refine ⟨y_hi - 1, fun i => ?_⟩
      have hσi : P.LCell k i = false := by
        by_contra hf; exact hlo ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false hf⟩⟩
      simp only [hσi, Bool.false_eq_true, ↓reduceIte]
      have hle : y_hi ≤ P.line i x := Finset.min'_le Y_hi _ (Finset.mem_image.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσi⟩, rfl⟩)
      linarith
  obtain ⟨y, hy⟩ := hex_y
  let p : E 2 := WithLp.toLp 2 ![x, y]
  have hnorm := hR p ((P.mem_region_iff _ p).mpr hy)
  have h0_le : |x| ≤ ‖p‖ := by simpa [p, Real.norm_eq_abs] using PiLp.norm_apply_le p (0 : Fin 2)
  have hR_le : R ≤ max R 0 := le_max_left R 0
  have h0_max : 0 ≤ max R 0 := le_max_right R 0
  have habs : -x ≤ |x| := neg_le_abs x
  linarith

private lemma RCell_not_bdd (k : Fin (n + 1)) : ¬ P.A.IsBoundedCell (P.RCell k) := by
  intro hB
  obtain ⟨R, hR⟩ := hB.2.exists_norm_le
  let x : ℝ := max P.xR (max R 0 + 1)
  have hxR' : P.xR ≤ x := le_max_left _ _
  have hx_pos : max R 0 + 1 ≤ x := le_max_right _ _
  have hex_y : ∃ y : ℝ, ∀ i : Fin n, if P.RCell k i then P.line i x < y else y < P.line i x := by
    let S_lo := Finset.univ.filter fun i => P.RCell k i = true
    let S_hi := Finset.univ.filter fun i => P.RCell k i = false
    by_cases hlo : S_lo.Nonempty
    · by_cases hhi : S_hi.Nonempty
      · let Y_lo := S_lo.image fun i => P.line i x
        let Y_hi := S_hi.image fun i => P.line i x
        let y_lo := Y_lo.max' (hlo.image _)
        let y_hi := Y_hi.min' (hhi.image _)
        have hlt_y : y_lo < y_hi := by
          obtain ⟨i, hi, hyl⟩ := Finset.mem_image.mp (Finset.max'_mem Y_lo (hlo.image _))
          obtain ⟨j, hj, hyh⟩ := Finset.mem_image.mp (Finset.min'_mem Y_hi (hhi.image _))
          dsimp only [y_lo, y_hi]; rw [← hyl, ← hyh]
          have hi' : (Finset.univ.filter fun r => P.m r < P.m i).card < k.1 := by
            simpa [RCell] using (Finset.mem_filter.mp hi).2
          have hj' : ¬ (Finset.univ.filter fun r => P.m r < P.m j).card < k.1 := by
            simpa [RCell] using (Finset.mem_filter.mp hj).2
          have hmi_lt_mj : P.m i < P.m j := by
            by_contra hnot
            have hsub : (Finset.univ.filter fun r => P.m r < P.m j) ⊆
                (Finset.univ.filter fun r => P.m r < P.m i) := fun r hr =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hr).2 (le_of_not_gt hnot)⟩
            have := Finset.card_le_card hsub; omega
          exact P.order_right hxR' hmi_lt_mj
        refine ⟨(y_lo + y_hi) / 2, fun i => ?_⟩
        cases hσi : P.RCell k i
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hle : y_hi ≤ P.line i x := Finset.min'_le Y_hi _ (Finset.mem_image.mpr
            ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσi⟩, rfl⟩)
          linarith
        · simp only [↓reduceIte]
          have hle : P.line i x ≤ y_lo := Finset.le_max' Y_lo _ (Finset.mem_image.mpr
            ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσi⟩, rfl⟩)
          linarith
      · let Y_lo := S_lo.image fun i => P.line i x
        let y_lo := Y_lo.max' (hlo.image _)
        refine ⟨y_lo + 1, fun i => ?_⟩
        have hσi : P.RCell k i = true := by
          by_contra hf; exact hhi ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hf⟩⟩
        simp only [hσi, ↓reduceIte]
        have hle : P.line i x ≤ y_lo := Finset.le_max' Y_lo _ (Finset.mem_image.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσi⟩, rfl⟩)
        linarith
    · have hhi : S_hi.Nonempty := by
        refine ⟨⟨0, by have := P.hn; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        by_contra hf; exact hlo ⟨⟨0, by have := P.hn; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false hf⟩⟩
      let Y_hi := S_hi.image fun i => P.line i x
      let y_hi := Y_hi.min' (hhi.image _)
      refine ⟨y_hi - 1, fun i => ?_⟩
      have hσi : P.RCell k i = false := by
        by_contra hf; exact hlo ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false hf⟩⟩
      simp only [hσi, Bool.false_eq_true, ↓reduceIte]
      have hle : y_hi ≤ P.line i x := Finset.min'_le Y_hi _ (Finset.mem_image.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσi⟩, rfl⟩)
      linarith
  obtain ⟨y, hy⟩ := hex_y
  let p : E 2 := WithLp.toLp 2 ![x, y]
  have hnorm := hR p ((P.mem_region_iff _ p).mpr hy)
  have h0_le : |x| ≤ ‖p‖ := by simpa [p, Real.norm_eq_abs] using PiLp.norm_apply_le p (0 : Fin 2)
  have hR_le : R ≤ max R 0 := le_max_left R 0
  have h0_max : 0 ≤ max R 0 := le_max_right R 0
  have habs : x ≤ |x| := le_abs_self x
  linarith

private lemma LR_disj {k₁ k₂ : Fin (n + 1)} (heq : P.LCell k₁ = P.RCell k₂) :
    k₁.1 = 0 ∨ k₁.1 = n := by
  by_contra hmid; push Not at hmid
  have hnegm : Function.Injective (fun i => -P.m i) := fun _ _ h => P.m_inj (neg_inj.mp h)
  obtain ⟨i_max, hi_max, _⟩ := rank_bij (fun i => -P.m i) hnegm 0 (by have := P.hn; omega)
  have hi_max_L : (Finset.univ.filter fun j => P.m i_max < P.m j).card = 0 := by
    have : (Finset.univ.filter fun j => P.m i_max < P.m j) =
        (Finset.univ.filter fun j => -P.m j < -P.m i_max) := by ext j; simp [neg_lt_neg_iff]
    rw [this, hi_max]
  have hi_max_R : (Finset.univ.filter fun j => P.m j < P.m i_max).card = n - 1 := by
    have hfilt : (Finset.univ.filter fun j => P.m j < P.m i_max) = Finset.univ.erase i_max := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      refine ⟨fun hlt h => lt_irrefl _ (h ▸ hlt), fun hne => ?_⟩
      rcases lt_or_gt_of_ne (fun h => hne (P.m_inj h)) with hlt | hgt
      · exact hlt
      · exfalso
        have hpos : 0 < (Finset.univ.filter fun r => P.m i_max < P.m r).card :=
          Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩⟩
        omega
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hL_val : P.LCell k₁ i_max = true := by dsimp [LCell]; rw [hi_max_L, decide_eq_true_eq]; omega
  have hR_val : P.RCell k₂ i_max = true := by rw [← heq]; exact hL_val
  have hk₂_eq : k₂.1 = n := by dsimp [RCell] at hR_val; rw [hi_max_R, decide_eq_true_eq] at hR_val; omega
  obtain ⟨i_min, hi_min, _⟩ := rank_bij P.m P.m_inj 0 (by have := P.hn; omega)
  have hi_min_L : (Finset.univ.filter fun j => P.m i_min < P.m j).card = n - 1 := by
    have hfilt : (Finset.univ.filter fun j => P.m i_min < P.m j) = Finset.univ.erase i_min := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      refine ⟨fun hlt h => lt_irrefl _ (h ▸ hlt), fun hne => ?_⟩
      rcases lt_or_gt_of_ne (fun h => hne (P.m_inj h)) with hlt | hgt
      · exfalso
        have hpos : 0 < (Finset.univ.filter fun r => P.m r < P.m i_min).card :=
          Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
        omega
      · exact hgt
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hR_min : P.RCell k₂ i_min = true := by dsimp [RCell]; rw [hi_min, decide_eq_true_eq]; omega
  have hL_min : P.LCell k₁ i_min = false := by dsimp [LCell]; rw [hi_min_L, decide_eq_false_iff_not]; omega
  rw [heq, hR_min] at hL_min; exact Bool.noConfusion hL_min

private noncomputable def quadCell (p : Fin n × Fin n) (b₁ b₂ : Bool) (k : Fin n) : Bool :=
  if k = p.1 then b₁ else if k = p.2 then b₂ else decide (P.line k ((P.pt p.1 p.2) 0) < (P.pt p.1 p.2) 1)

private noncomputable def leftCell (p : Fin n × Fin n) := P.quadCell p false true
private noncomputable def rightCell (p : Fin n × Fin n) := P.quadCell p true false
private noncomputable def belowCell (p : Fin n × Fin n) := P.quadCell p false false
private noncomputable def aboveCell (p : Fin n × Fin n) := P.quadCell p true true

private lemma pt_mem_closed_quad {p : Fin n × Fin n} (hp : p ∈ P.Pairs) (b₁ b₂ : Bool) :
    P.pt p.1 p.2 ∈ P.A.closedRegion (P.quadCell p b₁ b₂) := by
  rw [P.mem_closed_iff]; intro k; dsimp [quadCell]
  by_cases hk1 : k = p.1
  · subst hk1
    have h1 : (P.pt p.1 p.2) 1 = P.line p.1 ((P.pt p.1 p.2) 0) :=
      (P.mem_through_iff p.1 _).mp (P.pt_on_i p.1 p.2)
    cases b₁ <;> simp [h1]
  · by_cases hk2 : k = p.2
    · subst hk2
      have h2 : (P.pt p.1 p.2) 1 = P.line p.2 ((P.pt p.1 p.2) 0) :=
        (P.mem_through_iff p.2 _).mp (P.pt_on_j (P.pair_ne hp))
      simp only [hk1, ↓reduceIte]; cases b₂ <;> simp [h2]
    · simp only [hk1, hk2, ↓reduceIte]
      by_cases hlt : P.line k ((P.pt p.1 p.2) 0) < (P.pt p.1 p.2) 1
      · simp [hlt, hlt.le]
      · simp [hlt, le_of_not_gt hlt]

private lemma quad_nonempty {p : Fin n × Fin n} (hp : p ∈ P.Pairs) (b₁ b₂ : Bool) :
    (P.A.region (P.quadCell p b₁ b₂)).Nonempty := by
  let v := P.pt p.1 p.2
  have hlt_m := P.pair_lt hp; have hne := P.pair_ne hp
  have hv1 : v 1 = P.line p.1 (v 0) := (P.mem_through_iff p.1 v).mp (P.pt_on_i p.1 p.2)
  have hv2 : v 1 = P.line p.2 (v 0) := (P.mem_through_iff p.2 v).mp (P.pt_on_j hne)
  have hother_ne : ∀ k : Fin n, k ≠ p.1 → k ≠ p.2 → P.line k (v 0) ≠ v 1 := by
    intro k hk1 hk2 heq
    have hk_mem : k ∈ P.A.through v := (P.mem_through_iff k v).mpr heq.symm
    rw [P.pt_through hne, Finset.mem_insert, Finset.mem_singleton] at hk_mem
    rcases hk_mem with rfl | rfl; exact hk1 rfl; exact hk2 rfl
  let s1 : ℝ := if b₁ then 1 else -1
  let s2 : ℝ := if b₂ then 1 else -1
  let dx : ℝ := (s1 - s2) / (P.m p.2 - P.m p.1)
  let dy : ℝ := (P.m p.2 * s1 - P.m p.1 * s2) / (P.m p.2 - P.m p.1)
  have hmd_pos : 0 < P.m p.2 - P.m p.1 := sub_pos.mpr hlt_m
  have hstep1 : dy - P.m p.1 * dx = s1 := by dsimp [dx, dy]; field_simp [hmd_pos.ne']; ring
  have hstep2 : dy - P.m p.2 * dx = s2 := by dsimp [dx, dy]; field_simp [hmd_pos.ne']; ring
  let Other : Finset (Fin n) := Finset.univ.filter fun k => k ≠ p.1 ∧ k ≠ p.2
  have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ∀ k ∈ Other, ε * |dy - P.m k * dx| < |v 1 - P.line k (v 0)| := by
    by_cases hO : Other.Nonempty
    · let Gaps := Other.image fun k => |v 1 - P.line k (v 0)|
      let Slopes := Other.image fun k => |dy - P.m k * dx|
      let minGap := Gaps.min' (hO.image _)
      let maxSlope := Slopes.max' (hO.image _)
      have hgap_pos : 0 < minGap := by
        obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp (Finset.min'_mem Gaps (hO.image _))
        dsimp only [minGap]; rw [← heq]; have hk' := (Finset.mem_filter.mp hk).2
        exact abs_pos.mpr (sub_ne_zero.mpr (hother_ne k hk'.1 hk'.2).symm)
      have hslope_nn : 0 ≤ maxSlope := by
        obtain ⟨k, _, heq⟩ := Finset.mem_image.mp (Finset.max'_mem Slopes (hO.image _))
        dsimp only [maxSlope]; rw [← heq]; exact abs_nonneg _
      refine ⟨minGap / (2 * (maxSlope + 1)), by positivity, fun k hk => ?_⟩
      have hle1 : minGap ≤ |v 1 - P.line k (v 0)| := Finset.min'_le Gaps _ (Finset.mem_image.mpr ⟨k, hk, rfl⟩)
      have hle2 : |dy - P.m k * dx| ≤ maxSlope := Finset.le_max' Slopes _ (Finset.mem_image.mpr ⟨k, hk, rfl⟩)
      have hden_pos : 0 < 2 * (maxSlope + 1) := by linarith
      have hmul : minGap / (2 * (maxSlope + 1)) * |dy - P.m k * dx| ≤ minGap / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hden_pos zero_lt_two]; nlinarith
      linarith
    · exact ⟨1, zero_lt_one, fun k hk => False.elim (hO ⟨k, hk⟩)⟩
  obtain ⟨ε, hε_pos, hε⟩ := hex_eps
  let q : E 2 := WithLp.toLp 2 ![v 0 + ε * dx, v 1 + ε * dy]
  refine ⟨q, (P.mem_region_iff _ q).mpr fun k => ?_⟩
  dsimp [quadCell]
  by_cases hk1 : k = p.1
  · subst hk1
    have hdiff : q 1 - P.line p.1 (q 0) = ε * s1 := by
      change (v 1 + ε * dy) - (P.m p.1 * (v 0 + ε * dx) + P.c p.1) = ε * s1
      rw [hv1]; dsimp [line]; linear_combination ε * hstep1
    cases hb1 : b₁
    · simp only [Bool.false_eq_true, ↓reduceIte]; have hs : s1 = -1 := by simp [s1, hb1]
      rw [hs] at hdiff; linarith
    · simp only [↓reduceIte]; have hs : s1 = 1 := by simp [s1, hb1]
      rw [hs] at hdiff; linarith
  · by_cases hk2 : k = p.2
    · subst hk2; simp only [hk1, ↓reduceIte]
      have hdiff : q 1 - P.line p.2 (q 0) = ε * s2 := by
        change (v 1 + ε * dy) - (P.m p.2 * (v 0 + ε * dx) + P.c p.2) = ε * s2
        rw [hv2]; dsimp [line]; linear_combination ε * hstep2
      cases hb2 : b₂
      · simp only [Bool.false_eq_true, ↓reduceIte]; have hs : s2 = -1 := by simp [s2, hb2]
        rw [hs] at hdiff; linarith
      · simp only [↓reduceIte]; have hs : s2 = 1 := by simp [s2, hb2]
        rw [hs] at hdiff; linarith
    · simp only [hk1, hk2, ↓reduceIte]
      have hgap := hε k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1, hk2⟩)
      have hdiff : q 1 - P.line k (q 0) = (v 1 - P.line k (v 0)) + ε * (dy - P.m k * dx) := by
        change (v 1 + ε * dy) - (P.m k * (v 0 + ε * dx) + P.c k) =
          (v 1 - (P.m k * v 0 + P.c k)) + ε * (dy - P.m k * dx)
        ring
      have hbound : |ε * (dy - P.m k * dx)| < |v 1 - P.line k (v 0)| := by
        rw [abs_mul, abs_of_pos hε_pos]; exact hgap
      by_cases hlt : P.line k (v 0) < v 1
      · have hlt' : P.line k ((P.pt p.1 p.2) 0) < (P.pt p.1 p.2) 1 := hlt
        simp only [decide_eq_true hlt', ↓reduceIte]
        have h1 : |v 1 - P.line k (v 0)| = v 1 - P.line k (v 0) := abs_of_pos (sub_pos.mpr hlt)
        have h2 := neg_abs_le (ε * (dy - P.m k * dx))
        linarith
      · have hlt' : ¬ P.line k ((P.pt p.1 p.2) 0) < (P.pt p.1 p.2) 1 := hlt
        simp only [decide_eq_false hlt', Bool.false_eq_true, ↓reduceIte]
        have hgt : v 1 < P.line k (v 0) := lt_of_le_of_ne (le_of_not_gt hlt) (hother_ne k hk1 hk2).symm
        have h1 : |v 1 - P.line k (v 0)| = P.line k (v 0) - v 1 := by
          rw [abs_of_neg (sub_neg.mpr hgt), neg_sub]
        have h2 := le_abs_self (ε * (dy - P.m k * dx))
        linarith

private lemma vertex_of_quad {p : Fin n × Fin n} (hp : p ∈ P.Pairs) (σ : Fin n → Bool) :
    P.pt p.1 p.2 ∈ P.A.cellVertices σ ↔
      σ = P.leftCell p ∨ σ = P.rightCell p ∨ σ = P.belowCell p ∨ σ = P.aboveCell p := by
  constructor
  · intro hmem
    have hcl := (P.mem_closed_iff σ (P.pt p.1 p.2)).mp hmem.1
    have hother : ∀ k : Fin n, k ≠ p.1 → k ≠ p.2 →
        σ k = decide (P.line k ((P.pt p.1 p.2) 0) < (P.pt p.1 p.2) 1) := by
      intro k hk1 hk2
      have hk_not : k ∉ P.A.through (P.pt p.1 p.2) := by
        rw [P.pt_through (P.pair_ne hp), Finset.mem_insert, Finset.mem_singleton]
        push Not; exact ⟨hk1, hk2⟩
      have hne : (P.pt p.1 p.2) 1 ≠ P.line k ((P.pt p.1 p.2) 0) :=
        fun h => hk_not ((P.mem_through_iff k _).mpr h)
      have hclk := hcl k
      cases hσk : σ k
      · simp only [hσk, Bool.false_eq_true, ↓reduceIte] at hclk
        have hlt : (P.pt p.1 p.2) 1 < P.line k ((P.pt p.1 p.2) 0) := lt_of_le_of_ne hclk hne
        symm; rw [decide_eq_false_iff_not]; linarith
      · simp only [hσk, ↓reduceIte] at hclk
        have hlt : P.line k ((P.pt p.1 p.2) 0) < (P.pt p.1 p.2) 1 := lt_of_le_of_ne hclk hne.symm
        symm; rw [decide_eq_true_eq]; exact hlt
    have heq_quad : σ = P.quadCell p (σ p.1) (σ p.2) := by
      funext k; dsimp [quadCell]
      by_cases hk1 : k = p.1
      · subst hk1; simp
      · by_cases hk2 : k = p.2
        · subst hk2; simp [hk1]
        · simp only [hk1, hk2, ↓reduceIte]; exact hother k hk1 hk2
    rw [heq_quad]
    cases σ p.1 <;> cases σ p.2
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl) <;>
      exact ⟨P.pt_mem_closed_quad hp _ _, P.pt_card (P.pair_ne hp)⟩

private lemma leftCell_xmax {p : Fin n × Fin n} (hp : p ∈ P.Pairs) {x : E 2}
    (hx : x ∈ P.A.closedRegion (P.leftCell p)) :
    x 0 ≤ (P.pt p.1 p.2) 0 ∧ (x 0 = (P.pt p.1 p.2) 0 → x = P.pt p.1 p.2) := by
  rw [P.mem_closed_iff] at hx
  have hlt_m := P.pair_lt hp; have hne := P.pair_ne hp
  have hx1 : x 1 ≤ P.line p.1 (x 0) := by simpa [leftCell, quadCell] using hx p.1
  have hx2 : P.line p.2 (x 0) ≤ x 1 := by simpa [leftCell, quadCell, hne.symm] using hx p.2
  have hsub := P.line_sub hne (x 0)
  have hle : x 0 ≤ (P.pt p.1 p.2) 0 := by nlinarith
  refine ⟨hle, fun heq0 => ?_⟩
  have hline_eq : P.line p.1 (x 0) = P.line p.2 (x 0) := by nlinarith
  have hx1_eq : x 1 = P.line p.1 (x 0) := le_antisymm hx1 (by linarith)
  have hpt1_eq : (P.pt p.1 p.2) 1 = P.line p.1 ((P.pt p.1 p.2) 0) :=
    (P.mem_through_iff p.1 _).mp (P.pt_on_i p.1 p.2)
  ext k; fin_cases k
  · exact heq0
  · change x 1 = (P.pt p.1 p.2) 1; rw [hx1_eq, heq0, hpt1_eq]

private lemma rightCell_xmin {p : Fin n × Fin n} (hp : p ∈ P.Pairs) {x : E 2}
    (hx : x ∈ P.A.closedRegion (P.rightCell p)) :
    (P.pt p.1 p.2) 0 ≤ x 0 ∧ (x 0 = (P.pt p.1 p.2) 0 → x = P.pt p.1 p.2) := by
  rw [P.mem_closed_iff] at hx
  have hlt_m := P.pair_lt hp; have hne := P.pair_ne hp
  have hx1 : P.line p.1 (x 0) ≤ x 1 := by simpa [rightCell, quadCell] using hx p.1
  have hx2 : x 1 ≤ P.line p.2 (x 0) := by simpa [rightCell, quadCell, hne.symm] using hx p.2
  have hsub := P.line_sub hne (x 0)
  have hle : (P.pt p.1 p.2) 0 ≤ x 0 := by nlinarith
  refine ⟨hle, fun heq0 => ?_⟩
  have hline_eq : P.line p.1 (x 0) = P.line p.2 (x 0) := by nlinarith
  have hx1_eq : x 1 = P.line p.1 (x 0) := le_antisymm (by linarith) hx1
  have hpt1_eq : (P.pt p.1 p.2) 1 = P.line p.1 ((P.pt p.1 p.2) 0) :=
    (P.mem_through_iff p.1 _).mp (P.pt_on_i p.1 p.2)
  ext k; fin_cases k
  · exact heq0
  · change x 1 = (P.pt p.1 p.2) 1; rw [hx1_eq, heq0, hpt1_eq]

private lemma leftCell_inj {p₁ p₂ : Fin n × Fin n} (h₁ : p₁ ∈ P.Pairs) (h₂ : p₂ ∈ P.Pairs)
    (heq : P.leftCell p₁ = P.leftCell p₂) : p₁ = p₂ := by
  have hx1 := (P.leftCell_xmax h₁ (by rw [heq]; exact P.pt_mem_closed_quad h₂ _ _)).1
  have hx2 := (P.leftCell_xmax h₂ (by rw [← heq]; exact P.pt_mem_closed_quad h₁ _ _)).1
  have hv := (P.leftCell_xmax h₁ (by rw [heq]; exact P.pt_mem_closed_quad h₂ _ _)).2 (le_antisymm hx1 hx2)
  exact (P.pt_inj_pairs h₂ h₁ hv).symm

private lemma rightCell_inj {p₁ p₂ : Fin n × Fin n} (h₁ : p₁ ∈ P.Pairs) (h₂ : p₂ ∈ P.Pairs)
    (heq : P.rightCell p₁ = P.rightCell p₂) : p₁ = p₂ := by
  have hx1 := (P.rightCell_xmin h₁ (by rw [heq]; exact P.pt_mem_closed_quad h₂ _ _)).1
  have hx2 := (P.rightCell_xmin h₂ (by rw [← heq]; exact P.pt_mem_closed_quad h₁ _ _)).1
  have hv := (P.rightCell_xmin h₁ (by rw [heq]; exact P.pt_mem_closed_quad h₂ _ _)).2 (le_antisymm hx2 hx1)
  exact (P.pt_inj_pairs h₂ h₁ hv).symm

private lemma exists_rightCell_of_bdd_below {σ : Fin n → Bool}
    (hne_reg : (P.A.region σ).Nonempty) (hbdd : ∃ B : ℝ, ∀ x ∈ P.A.region σ, B ≤ x 0) :
    ∃ p ∈ P.Pairs, σ = P.rightCell p := by
  obtain ⟨x₀, hx₀⟩ := hne_reg
  obtain ⟨B, hB⟩ := hbdd
  have hx₀' := (P.mem_region_iff σ x₀).mp hx₀
  let Cand : Finset (Fin n × Fin n) := P.Pairs.filter fun p => σ p.1 = true ∧ σ p.2 = false
  have hCand_ne : Cand.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    let S_lo := Finset.univ.filter fun i => σ i = true
    let S_hi := Finset.univ.filter fun i => σ i = false
    have hslope_le : ∀ i ∈ S_lo, ∀ j ∈ S_hi, P.m j ≤ P.m i := by
      intro i hi j hj; by_contra hlt
      have hmem : (i, j) ∈ Cand := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hlt⟩,
          (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2⟩
      rw [hempty] at hmem; exact Finset.notMem_empty _ hmem
    let slope : ℝ :=
      if hhi : S_hi.Nonempty then (S_hi.image P.m).max' (hhi.image _)
      else if hlo : S_lo.Nonempty then (S_lo.image P.m).min' (hlo.image _)
      else 0
    have hhi_le : ∀ j ∈ S_hi, P.m j ≤ slope := by
      intro j hj; have hhi : S_hi.Nonempty := ⟨j, hj⟩
      dsimp [slope]; rw [dif_pos hhi]; exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hj)
    have hlo_ge : ∀ i ∈ S_lo, slope ≤ P.m i := by
      intro i hi; dsimp [slope]; split_ifs with hhi hlo
      · obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp (Finset.max'_mem (S_hi.image P.m) (hhi.image _))
        rw [← hjeq]; exact hslope_le i hi j hj
      · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hi)
      · exact False.elim (hlo ⟨i, hi⟩)
    let t : ℝ := max (x₀ 0 - B) 0 + 1
    have ht_pos : 0 < t := by positivity
    let q : E 2 := WithLp.toLp 2 ![x₀ 0 - t, x₀ 1 - t * slope]
    have hq_mem : q ∈ P.A.region σ := by
      rw [P.mem_region_iff]; intro k; have hxk := hx₀' k
      cases hσk : σ k
      · simp only [hσk, Bool.false_eq_true, ↓reduceIte] at hxk ⊢
        have hk := hhi_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσk⟩)
        change x₀ 1 - t * slope < P.m k * (x₀ 0 - t) + P.c k; dsimp [line] at hxk; nlinarith
      · simp only [hσk, ↓reduceIte] at hxk ⊢
        have hk := hlo_ge k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσk⟩)
        change P.m k * (x₀ 0 - t) + P.c k < x₀ 1 - t * slope; dsimp [line] at hxk; nlinarith
    have hqB := hB q hq_mem; change B ≤ x₀ 0 - t at hqB
    have : x₀ 0 - B ≤ max (x₀ 0 - B) 0 := le_max_left _ _; linarith
  let xCands : Finset ℝ := Cand.image fun p => (P.pt p.1 p.2) 0
  obtain ⟨p, hpC, hmax_eq⟩ := Finset.mem_image.mp (Finset.max'_mem xCands (hCand_ne.image _))
  have hpP : p ∈ P.Pairs := (Finset.mem_filter.mp hpC).1
  have hp1 : σ p.1 = true := (Finset.mem_filter.mp hpC).2.1
  have hp2 : σ p.2 = false := (Finset.mem_filter.mp hpC).2.2
  have hmax_ge : ∀ q ∈ Cand, (P.pt q.1 q.2) 0 ≤ (P.pt p.1 p.2) 0 := fun q hqC => by
    rw [hmax_eq]; exact Finset.le_max' xCands _ (Finset.mem_image_of_mem _ hqC)
  let v := P.pt p.1 p.2
  have hlt_m := P.pair_lt hpP; have hne := P.pair_ne hpP
  have hv_lt_x₀ : v 0 < x₀ 0 := by
    have h1 : P.line p.1 (x₀ 0) < x₀ 1 := by simpa [hp1] using hx₀' p.1
    have h2 : x₀ 1 < P.line p.2 (x₀ 0) := by simpa [hp2] using hx₀' p.2
    have hsub := P.line_sub hne (x₀ 0); nlinarith
  have hv_closed : v ∈ P.A.closedRegion σ := by
    rw [P.mem_closed_iff]; intro k
    by_cases hk1 : k = p.1
    · subst hk1; have h1 : v 1 = P.line p.1 (v 0) := (P.mem_through_iff p.1 v).mp (P.pt_on_i p.1 p.2)
      simp [hp1, h1]
    · by_cases hk2 : k = p.2
      · subst hk2; have h2 : v 1 = P.line p.2 (v 0) := (P.mem_through_iff p.2 v).mp (P.pt_on_j hne)
        simp [hp2, h2]
      · have hv1 : v 1 = P.line p.1 (v 0) := (P.mem_through_iff p.1 v).mp (P.pt_on_i p.1 p.2)
        have hv2 : v 1 = P.line p.2 (v 0) := (P.mem_through_iff p.2 v).mp (P.pt_on_j hne)
        cases hσk : σ k
        · simp only [Bool.false_eq_true, ↓reduceIte]
          by_contra hgt; have hlt : P.line k (v 0) < v 1 := lt_of_not_ge hgt
          have hx₀k : x₀ 1 < P.line k (x₀ 0) := by simpa [hσk] using hx₀' k
          have hx₀1 : P.line p.1 (x₀ 0) < x₀ 1 := by simpa [hp1] using hx₀' p.1
          have hm1_lt : P.m p.1 < P.m k := by
            have h1 : (P.m k - P.m p.1) * (x₀ 0 - v 0) =
                (P.line k (x₀ 0) - P.line p.1 (x₀ 0)) - (P.line k (v 0) - P.line p.1 (v 0)) := by
              dsimp [line]; ring
            nlinarith
          have hp1k_C : (p.1, k) ∈ Cand := Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1_lt⟩, hp1, hσk⟩
          have hge_max := hmax_ge (p.1, k) hp1k_C
          have hsub := P.line_sub (Ne.symm hk1) (v 0)
          have hgt_pt : v 0 < (P.pt p.1 k) 0 := by nlinarith
          exact not_le_of_gt hgt_pt hge_max
        · simp only [↓reduceIte]
          by_contra hgt; have hlt : v 1 < P.line k (v 0) := lt_of_not_ge hgt
          have hx₀k : P.line k (x₀ 0) < x₀ 1 := by simpa [hσk] using hx₀' k
          have hx₀2 : x₀ 1 < P.line p.2 (x₀ 0) := by simpa [hp2] using hx₀' p.2
          have hmk_lt : P.m k < P.m p.2 := by
            have h1 : (P.m p.2 - P.m k) * (x₀ 0 - v 0) =
                (P.line p.2 (x₀ 0) - P.line k (x₀ 0)) - (P.line p.2 (v 0) - P.line k (v 0)) := by
              dsimp [line]; ring
            nlinarith
          have hkp2_C : (k, p.2) ∈ Cand := Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk_lt⟩, hσk, hp2⟩
          have hge_max := hmax_ge (k, p.2) hkp2_C
          have hsub := P.line_sub hk2 (v 0)
          have hgt_pt : v 0 < (P.pt k p.2) 0 := by nlinarith
          exact not_le_of_gt hgt_pt hge_max
  have hcases := (P.vertex_of_quad hpP σ).mp ⟨hv_closed, P.pt_card hne⟩
  refine ⟨p, hpP, ?_⟩
  rcases hcases with hL | hR | hB' | hA'
  · exfalso; have := congrFun hL p.1; simp [leftCell, quadCell, hp1] at this
  · exact hR
  · exfalso; have := congrFun hB' p.1; simp [belowCell, quadCell, hp1] at this
  · exfalso; have := congrFun hA' p.2; simp [aboveCell, quadCell, hne.symm, hp2] at this

private lemma leftCell_bdd_iff {p : Fin n × Fin n} (hp : p ∈ P.Pairs) :
    P.A.IsBoundedCell (P.leftCell p) ↔ ∀ k : Fin (n + 1), P.leftCell p ≠ P.LCell k := by
  constructor
  · intro hB k heq; rw [heq] at hB; exact P.LCell_not_bdd k hB
  · intro hne_L
    refine ⟨P.quad_nonempty hp false true, ?_⟩
    rw [Metric.isBounded_iff_subset_closedBall 0]
    let M_x : ℝ := max |P.xL| |(P.pt p.1 p.2) 0|
    let M_y : ℝ := (|P.m p.1| + |P.m p.2|) * M_x + (|P.c p.1| + |P.c p.2|)
    refine ⟨M_x + M_y + 1, fun x hx => ?_⟩
    have hx_closed : x ∈ P.A.closedRegion (P.leftCell p) := by
      rw [P.mem_closed_iff]; intro k
      have hxk := (P.mem_region_iff _ x).mp hx k
      cases hlk : P.leftCell p k <;> simp only [hlk, Bool.false_eq_true, ↓reduceIte] at hxk ⊢ <;> exact hxk.le
    have hx_le_v := (P.leftCell_xmax hp hx_closed).1
    have hxL_le : P.xL ≤ x 0 := by
      by_contra hlt
      obtain ⟨k, hk⟩ := P.mem_left_eq_LCell hx (le_of_not_ge hlt)
      exact hne_L k hk
    have habs_x : |x 0| ≤ M_x := by
      rw [abs_le]
      have h1 := neg_abs_le P.xL; have h2 := le_abs_self ((P.pt p.1 p.2) 0)
      have h3 : |P.xL| ≤ M_x := le_max_left _ _; have h4 : |(P.pt p.1 p.2) 0| ≤ M_x := le_max_right _ _
      constructor <;> linarith
    have hx_reg := (P.mem_region_iff _ x).mp hx
    have hne := P.pair_ne hp
    have hx1 : x 1 < P.line p.1 (x 0) := by simpa [leftCell, quadCell] using hx_reg p.1
    have hx2 : P.line p.2 (x 0) < x 1 := by simpa [leftCell, quadCell, hne.symm] using hx_reg p.2
    have habs_l : ∀ i : Fin n, |P.line i (x 0)| ≤ |P.m i| * M_x + |P.c i| := fun i => by
      dsimp [line]
      calc |P.m i * x 0 + P.c i| ≤ |P.m i * x 0| + |P.c i| := abs_add_le _ _
        _ = |P.m i| * |x 0| + |P.c i| := by rw [abs_mul]
        _ ≤ |P.m i| * M_x + |P.c i| := add_le_add (mul_le_mul_of_nonneg_left habs_x (abs_nonneg _)) (le_refl _)
    have habs_y : |x 1| ≤ M_y := by
      rw [abs_le]
      have h1 := (le_abs_self _).trans (habs_l p.1)
      have h2 := neg_abs_le (P.line p.2 (x 0)); have h2' := habs_l p.2
      have hMx_nn : 0 ≤ M_x := le_trans (abs_nonneg _) (le_max_left _ _)
      have hM1 : 0 ≤ |P.m p.1| * M_x := mul_nonneg (abs_nonneg _) hMx_nn
      have hM2 : 0 ≤ |P.m p.2| * M_x := mul_nonneg (abs_nonneg _) hMx_nn
      have hc1 := abs_nonneg (P.c p.1); have hc2 := abs_nonneg (P.c p.2)
      dsimp [M_y]; constructor <;> linarith
    rw [Metric.mem_closedBall, dist_zero_right]
    have hMx_nn : 0 ≤ M_x := le_trans (abs_nonneg _) (le_max_left _ _)
    have hMy_nn : 0 ≤ M_y := le_trans (abs_nonneg _) habs_y
    have hnorm_sq : ‖x‖ ^ 2 ≤ (M_x + M_y + 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      have hsqx : x 0 ^ 2 ≤ M_x ^ 2 := by nlinarith [sq_abs (x 0), abs_nonneg (x 0)]
      have hsqy : x 1 ^ 2 ≤ M_y ^ 2 := by nlinarith [sq_abs (x 1), abs_nonneg (x 1)]
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg x) (by linarith)).mp hnorm_sq

private lemma bdd_card_ge : P.Pairs.card ≤ (Finset.univ.filter P.A.IsBoundedCell).card + (n - 1) := by
  have hn := P.hn
  let Bdd := Finset.univ.filter P.A.IsBoundedCell
  have hcard_split : P.Pairs.card = (P.Pairs.filter fun p => P.A.IsBoundedCell (P.leftCell p)).card +
      (P.Pairs.filter fun p => ¬ P.A.IsBoundedCell (P.leftCell p)).card :=
    (Finset.card_filter_add_card_filter_not (s := P.Pairs) (fun p => P.A.IsBoundedCell (P.leftCell p))).symm
  have h1 : (P.Pairs.filter fun p => P.A.IsBoundedCell (P.leftCell p)).card ≤ Bdd.card := by
    refine Finset.card_le_card_of_injOn P.leftCell ?_ ?_
    · intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      exact P.leftCell_inj (Finset.mem_filter.mp hp₁).1 (Finset.mem_filter.mp hp₂).1 heq
  let Mid : Finset (Fin (n + 1)) := Finset.univ.filter fun k => 1 ≤ k.1 ∧ k.1 ≤ n - 1
  have hMid_card : Mid.card = n - 1 := by
    calc Mid.card = ((Finset.range (n - 1)).attach.image fun j =>
            (⟨j.1 + 1, by have := Finset.mem_range.mp j.2; have := P.hn; omega⟩ : Fin (n + 1))).card := by
          congr 1; ext k
          simp only [Mid, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists]
          refine ⟨fun ⟨h1, h2⟩ => ⟨k.1 - 1, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩,
            by rintro ⟨j, hj, rfl⟩; have := Finset.mem_range.mp hj; dsimp; omega⟩
      _ = n - 1 := by
          rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (by
            have := congrArg Fin.val h; dsimp at this; omega)),
            Finset.card_attach, Finset.card_range]
  have hex_k : ∀ p ∈ P.Pairs, ¬ P.A.IsBoundedCell (P.leftCell p) →
      ∃ k ∈ Mid, P.leftCell p = P.LCell k := by
    intro p hp hnb
    have hnot := mt (P.leftCell_bdd_iff hp).mpr hnb; push Not at hnot
    obtain ⟨k, hk⟩ := hnot
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hk⟩
    · by_contra h0; have hk0 : k.1 = 0 := by omega
      have h2 : P.leftCell p p.2 = true := by simp [leftCell, quadCell, (P.pair_ne hp).symm]
      rw [hk] at h2; simp [LCell, hk0] at h2
    · by_contra hn'; have hkn : k.1 = n := by omega
      have h1' : P.leftCell p p.1 = false := by simp [leftCell, quadCell]
      rw [hk] at h1'
      have hlt : (Finset.univ.filter fun j => P.m p.1 < P.m j).card < n := by
        have : (Finset.univ.filter fun j => P.m p.1 < P.m j) ⊂ Finset.univ := by
          rw [Finset.ssubset_univ_iff]; intro hall
          have : p.1 ∈ Finset.univ.filter (fun j => P.m p.1 < P.m j) := by rw [hall]; exact Finset.mem_univ _
          exact lt_irrefl _ (Finset.mem_filter.mp this).2
        exact (Finset.card_lt_card this).trans_eq (by rw [Finset.card_univ, Fintype.card_fin])
      dsimp [LCell] at h1'; rw [hkn, decide_eq_true hlt] at h1'; exact Bool.noConfusion h1'
  let f_k : Fin n × Fin n → Fin (n + 1) := fun p =>
    if h : p ∈ P.Pairs ∧ ¬ P.A.IsBoundedCell (P.leftCell p) then (hex_k p h.1 h.2).choose else 0
  have h2 : (P.Pairs.filter fun p => ¬ P.A.IsBoundedCell (P.leftCell p)).card ≤ n - 1 := by
    rw [← hMid_card]
    refine Finset.card_le_card_of_injOn f_k ?_ ?_
    · intro p hp; have h' := Finset.mem_filter.mp hp
      dsimp [f_k]; rw [dif_pos h']; exact (hex_k p h'.1 h'.2).choose_spec.1
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1' := Finset.mem_filter.mp hp₁; have h2' := Finset.mem_filter.mp hp₂
      dsimp [f_k] at heq; rw [dif_pos h1', dif_pos h2'] at heq
      have hL1 := (hex_k p₁ h1'.1 h1'.2).choose_spec.2
      have hL2 := (hex_k p₂ h2'.1 h2'.2).choose_spec.2
      rw [heq] at hL1; exact P.leftCell_inj h1'.1 h2'.1 (hL1.trans hL2.symm)
  change P.Pairs.card ≤ Bdd.card + (n - 1)
  omega

private lemma no_three_on_line {σ : Fin n → Bool} {ln : Fin n}
    (a b c_pt : P.A.cellVertices σ)
    (ha : ln ∈ P.A.through a.1) (hb : ln ∈ P.A.through b.1) (hc : ln ∈ P.A.through c_pt.1)
    (hbet : (b.1 0 - a.1 0) * (c_pt.1 0 - b.1 0) > 0) : False := by
  obtain ⟨qb, hqbP, hb_eq⟩ := P.vertex_mem_pairs b.2.2
  have hne_qb := P.pair_ne hqbP
  have hb_th : P.A.through b.1 = {qb.1, qb.2} := by rw [hb_eq]; exact P.pt_through hne_qb
  have hln_in : ln ∈ ({qb.1, qb.2} : Finset (Fin n)) := by rw [← hb_th]; exact hb
  rw [Finset.mem_insert, Finset.mem_singleton] at hln_in
  let r_ln : Fin n := if ln = qb.1 then qb.2 else qb.1
  have hr_ne : r_ln ≠ ln := by rcases hln_in with rfl | rfl <;> simp [r_ln, hne_qb, hne_qb.symm]
  have hb_pt : b.1 = P.pt ln r_ln := by
    apply simple_through_inj P.hS b.2.2
    rw [P.pt_through hr_ne.symm]; intro x hx; rw [hb_th] at hx
    rcases hln_in with rfl | rfl <;> simp [r_ln, hne_qb.symm] at hx ⊢ <;> tauto
  have ha_y : a.1 1 = P.line ln (a.1 0) := (P.mem_through_iff ln a.1).mp ha
  have hc_y : c_pt.1 1 = P.line ln (c_pt.1 0) := (P.mem_through_iff ln c_pt.1).mp hc
  have ha_cl := (P.mem_closed_iff σ a.1).mp a.2.1 r_ln
  have hc_cl := (P.mem_closed_iff σ c_pt.1).mp c_pt.2.1 r_ln
  have hsub_a := P.line_sub hr_ne.symm (a.1 0)
  have hsub_c := P.line_sub hr_ne.symm (c_pt.1 0)
  rw [← hb_pt] at hsub_a hsub_c
  have hm_ne : P.m ln - P.m r_ln ≠ 0 := sub_ne_zero.mpr (fun h => hr_ne.symm (P.m_inj h))
  have hprod_neg : (P.line ln (a.1 0) - P.line r_ln (a.1 0)) *
      (P.line ln (c_pt.1 0) - P.line r_ln (c_pt.1 0)) < 0 := by
    rw [hsub_a, hsub_c]
    have : (P.m ln - P.m r_ln) * (a.1 0 - b.1 0) * ((P.m ln - P.m r_ln) * (c_pt.1 0 - b.1 0)) =
        -((P.m ln - P.m r_ln) ^ 2 * ((b.1 0 - a.1 0) * (c_pt.1 0 - b.1 0))) := by ring
    rw [this]; exact neg_lt_zero.mpr (mul_pos (sq_pos_of_ne_zero hm_ne) hbet)
  rw [ha_y] at ha_cl; rw [hc_y] at hc_cl
  cases hσr : σ r_ln <;> simp only [hσr, Bool.false_eq_true, ↓reduceIte] at ha_cl hc_cl <;> nlinarith

private lemma cell_diam_bound {σ : Fin n → Bool} (hB : P.A.IsBoundedCell σ) :
    2 * P.A.cellDiam σ ≤ (P.Pairs.filter fun p => P.pt p.1 p.2 ∈ P.A.cellVertices σ).card := by
  let Vσ : Finset (Fin n × Fin n) := P.Pairs.filter fun p => P.pt p.1 p.2 ∈ P.A.cellVertices σ
  let eV : Vσ ≃ P.A.cellVertices σ :=
    { toFun := fun p => ⟨P.pt p.1.1 p.1.2, (Finset.mem_filter.mp p.2).2⟩
      invFun := fun v =>
        let hex := P.vertex_mem_pairs v.2.2
        ⟨hex.choose, Finset.mem_filter.mpr ⟨hex.choose_spec.1,
          by rw [← hex.choose_spec.2]; exact v.2⟩⟩
      left_inv := fun p => by
        apply Subtype.ext
        have hpP := (Finset.mem_filter.mp p.2).1
        have hex := P.vertex_mem_pairs (P.pt_card (P.pair_ne hpP))
        exact P.pt_inj_pairs hex.choose_spec.1 hpP hex.choose_spec.2.symm
      right_inv := fun v => Subtype.ext (P.vertex_mem_pairs v.2.2).choose_spec.2.symm }
  have : Fintype (P.A.cellVertices σ) := Fintype.ofEquiv Vσ eV
  have hcard_V : Fintype.card (P.A.cellVertices σ) = Vσ.card := by
    rw [Fintype.card_congr eV.symm, Fintype.card_coe]
  rw [← hcard_V]
  have hdeg2 : ∀ v : P.A.cellVertices σ, ((P.A.cellGraph σ).neighborFinset v).card = 2 := by
    intro v
    obtain ⟨p, hpP, hv_eq⟩ := P.vertex_mem_pairs v.2.2
    have hne_p := P.pair_ne hpP
    have hv_th : P.A.through v.1 = {p.1, p.2} := by rw [hv_eq]; exact P.pt_through hne_p
    have hon_line : ∀ i j : Fin n, i ≠ j → P.A.through v.1 = {i, j} →
        ∃! w : P.A.cellVertices σ, w ≠ v ∧ i ∈ P.A.through w.1 := by
      intro i j hij hth_ij
      have hvi : v.1 1 = P.line i (v.1 0) := (P.mem_through_iff i v.1).mp (by rw [hth_ij]; simp)
      have hvj : v.1 1 = P.line j (v.1 0) := (P.mem_through_iff j v.1).mp (by rw [hth_ij]; simp)
      let dir : ℝ := if (σ j = true ↔ P.m j < P.m i) then 1 else -1
      have hdir_ne : dir ≠ 0 := by dsimp [dir]; split_ifs <;> norm_num
      have hdir_sq : dir * dir = 1 := by dsimp [dir]; split_ifs <;> norm_num
      have hdir_good : ∀ t : ℝ, 0 < t →
          if σ j then P.line j (v.1 0 + t * dir) < P.line i (v.1 0 + t * dir)
          else P.line i (v.1 0 + t * dir) < P.line j (v.1 0 + t * dir) := by
        intro t ht
        have hdiff : P.line i (v.1 0 + t * dir) - P.line j (v.1 0 + t * dir) = (P.m i - P.m j) * (t * dir) := by
          have h0 : P.line i (v.1 0) - P.line j (v.1 0) = 0 := by linarith
          dsimp [line] at h0 ⊢; linarith
        cases hσj : σ j
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rcases lt_or_gt_of_ne (fun h => hij (P.m_inj h)) with hlt | hgt
          · have hd1 : dir = 1 := by dsimp [dir]; simp [hσj, not_lt.mpr hlt.le]
            have hdiff' : P.line i (v.1 0 + t * dir) - P.line j (v.1 0 + t * dir) = (P.m i - P.m j) * (t * 1) := by
              rw [hdiff, hd1]
            nlinarith
          · have hd1 : dir = -1 := by dsimp [dir]; simp [hσj, hgt]
            have hdiff' : P.line i (v.1 0 + t * dir) - P.line j (v.1 0 + t * dir) = (P.m i - P.m j) * (t * (-1)) := by
              rw [hdiff, hd1]
            nlinarith
        · simp only [↓reduceIte]
          rcases lt_or_gt_of_ne (fun h => hij (P.m_inj h)) with hlt | hgt
          · have hd1 : dir = -1 := by dsimp [dir]; simp [hσj, not_lt.mpr hlt.le]
            have hdiff' : P.line i (v.1 0 + t * dir) - P.line j (v.1 0 + t * dir) = (P.m i - P.m j) * (t * (-1)) := by
              rw [hdiff, hd1]
            nlinarith
          · have hd1 : dir = 1 := by dsimp [dir]; simp [hσj, hgt]
            have hdiff' : P.line i (v.1 0 + t * dir) - P.line j (v.1 0 + t * dir) = (P.m i - P.m j) * (t * 1) := by
              rw [hdiff, hd1]
            nlinarith
      have hw_dir : ∀ w : P.A.cellVertices σ, w ≠ v → i ∈ P.A.through w.1 →
          0 < (w.1 0 - v.1 0) * dir := by
        intro w hwv hwi
        have hw0_ne := P.hx_inj w.1 v.1 w.2.2 v.2.2 (fun h => hwv (Subtype.ext h))
        have hwi_eq : w.1 1 = P.line i (w.1 0) := (P.mem_through_iff i w.1).mp hwi
        have hwj_cl := (P.mem_closed_iff σ w.1).mp w.2.1 j
        by_contra hnot
        have hneg : (w.1 0 - v.1 0) * dir < 0 :=
          lt_of_le_of_ne (le_of_not_gt hnot) (mul_ne_zero (sub_ne_zero.mpr hw0_ne) hdir_ne)
        let t := -(w.1 0 - v.1 0) * dir
        have ht_pos : 0 < t := by linarith
        have hdiff_w : P.line i (w.1 0) - P.line j (w.1 0) =
            -(P.line i (v.1 0 + t * dir) - P.line j (v.1 0 + t * dir)) := by
          have h0 : P.line i (v.1 0) - P.line j (v.1 0) = 0 := by linarith
          have ht_eq : t * dir = -(w.1 0 - v.1 0) := by dsimp [t]; linear_combination -(w.1 0 - v.1 0) * hdir_sq
          dsimp [line] at h0 ⊢; linear_combination 2 * h0 + (P.m i - P.m j) * ht_eq
        have hg := hdir_good t ht_pos
        cases hσj : σ j <;> simp only [hσj, Bool.false_eq_true, ↓reduceIte] at hg hwj_cl <;> linarith
      let Hits : Finset (Fin n) := Finset.univ.filter fun k =>
        k ≠ i ∧ k ≠ j ∧ 0 < ((P.pt i k) 0 - v.1 0) * dir
      have hHits_ne : Hits.Nonempty := by
        by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
        obtain ⟨x₀, hx₀⟩ := hB.1
        have hx₀' := (P.mem_region_iff σ x₀).mp hx₀
        let r_vec : E 2 := WithLp.toLp 2 ![dir, P.m i * dir]
        have hr_ne : r_vec ≠ 0 := fun h0 => hdir_ne (congrArg (fun z : E 2 => z 0) h0)
        refine unbounded_ray_contradiction hB.2 x₀ r_vec hr_ne fun t ht => ?_
        rw [P.mem_region_iff]; intro k; have hxk := hx₀' k
        by_cases hki : k = i
        · rw [hki] at hxk ⊢
          have hlin : P.line i (x₀ 0 + t * dir) - (x₀ 1 + t * (P.m i * dir)) = P.line i (x₀ 0) - x₀ 1 := by
            dsimp [line]; ring
          cases hσi : σ i <;> simp only [hσi, Bool.false_eq_true, ↓reduceIte] at hxk ⊢
          · change x₀ 1 + t * (P.m i * dir) < P.line i (x₀ 0 + t * dir); linarith
          · change P.line i (x₀ 0 + t * dir) < x₀ 1 + t * (P.m i * dir); linarith
        · by_cases hkj : k = j
          · rw [hkj] at hxk ⊢
            have hlin : (x₀ 1 + t * (P.m i * dir)) - P.line j (x₀ 0 + t * dir) =
                (x₀ 1 - P.line j (x₀ 0)) + (P.line i (v.1 0 + t * dir) - P.line j (v.1 0 + t * dir)) := by
              have h0 : P.line i (v.1 0) - P.line j (v.1 0) = 0 := by linarith
              dsimp [line] at h0 ⊢; linarith
            have hg := hdir_good t ht
            cases hσj : σ j <;> simp only [hσj, Bool.false_eq_true, ↓reduceIte] at hxk hg ⊢
            · change x₀ 1 + t * (P.m i * dir) < P.line j (x₀ 0 + t * dir); linarith
            · change P.line j (x₀ 0 + t * dir) < x₀ 1 + t * (P.m i * dir); linarith
          · have hk_not : k ∉ Hits := by rw [hempty]; exact Finset.notMem_empty k
            have hnot_pos : ((P.pt i k) 0 - v.1 0) * dir ≤ 0 := le_of_not_gt fun hpos =>
              hk_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki, hkj, hpos⟩)
            have hk_v_ne : P.line k (v.1 0) ≠ P.line i (v.1 0) := by
              intro heq
              have hmem : k ∈ P.A.through v.1 := (P.mem_through_iff k v.1).mpr (by linarith)
              rw [hth_ij, Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with rfl | rfl; exact hki rfl; exact hkj rfl
            have hv_cl_k := (P.mem_closed_iff σ v.1).mp v.2.1 k
            have hsub_v := P.line_sub (Ne.symm hki) (v.1 0)
            have hprod_sign : (P.m i - P.m k) * dir * (P.line i (v.1 0) - P.line k (v.1 0)) ≥ 0 := by
              have h2 : (P.m i - P.m k) * dir * (P.line i (v.1 0) - P.line k (v.1 0)) =
                  (P.m i - P.m k) ^ 2 * (-(((P.pt i k) 0 - v.1 0) * dir)) := by rw [hsub_v]; ring
              rw [h2]; exact mul_nonneg (sq_nonneg _) (by linarith)
            have hlin : (x₀ 1 + t * (P.m i * dir)) - P.line k (x₀ 0 + t * dir) =
                (x₀ 1 - P.line k (x₀ 0)) + t * ((P.m i - P.m k) * dir) := by dsimp [line]; ring
            cases hσk : σ k <;> simp only [hσk, Bool.false_eq_true, ↓reduceIte] at hxk hv_cl_k ⊢
            · have hlt_v : P.line i (v.1 0) < P.line k (v.1 0) := lt_of_le_of_ne (by linarith) hk_v_ne.symm
              have hslope_le : (P.m i - P.m k) * dir ≤ 0 := by nlinarith
              change x₀ 1 + t * (P.m i * dir) < P.line k (x₀ 0 + t * dir); nlinarith
            · have hlt_v : P.line k (v.1 0) < P.line i (v.1 0) := lt_of_le_of_ne (by linarith) hk_v_ne
              have hslope_ge : 0 ≤ (P.m i - P.m k) * dir := by nlinarith
              change P.line k (x₀ 0 + t * dir) < x₀ 1 + t * (P.m i * dir); nlinarith
      let dists : Finset ℝ := Hits.image fun k => ((P.pt i k) 0 - v.1 0) * dir
      obtain ⟨k₀, hk₀H, hmin_eq⟩ := Finset.mem_image.mp (Finset.min'_mem dists (hHits_ne.image _))
      have hk₀i : k₀ ≠ i := (Finset.mem_filter.mp hk₀H).2.1
      have hk₀j : k₀ ≠ j := (Finset.mem_filter.mp hk₀H).2.2.1
      let w₀ : E 2 := P.pt i k₀
      have ht₀_pos : 0 < (w₀ 0 - v.1 0) * dir := (Finset.mem_filter.mp hk₀H).2.2.2
      have hmin_le : ∀ k ∈ Hits, (w₀ 0 - v.1 0) * dir ≤ ((P.pt i k) 0 - v.1 0) * dir := fun k hkH => by
        rw [hmin_eq]; exact Finset.min'_le dists _ (Finset.mem_image_of_mem _ hkH)
      have hw₀_x : w₀ 0 = v.1 0 + ((w₀ 0 - v.1 0) * dir) * dir := by
        linear_combination -(w₀ 0 - v.1 0) * hdir_sq
      have hw₀_y : w₀ 1 = P.line i (w₀ 0) := (P.mem_through_iff i w₀).mp (P.pt_on_i i k₀)
      have hw₀_cl : w₀ ∈ P.A.closedRegion σ := by
        rw [P.mem_closed_iff]; intro k
        by_cases hki : k = i
        · rw [hki]; cases σ i <;> simp [hw₀_y]
        · by_cases hkj : k = j
          · rw [hkj]
            have hg := hdir_good ((w₀ 0 - v.1 0) * dir) ht₀_pos
            rw [← hw₀_x] at hg; rw [hw₀_y]
            cases hσj : σ j <;> simp only [hσj, Bool.false_eq_true, ↓reduceIte] at hg ⊢ <;> exact hg.le
          · have hv_cl_k := (P.mem_closed_iff σ v.1).mp v.2.1 k
            have hk_v_ne : P.line k (v.1 0) ≠ P.line i (v.1 0) := by
              intro heq
              have hmem : k ∈ P.A.through v.1 := (P.mem_through_iff k v.1).mpr (by linarith)
              rw [hth_ij, Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with rfl | rfl; exact hki rfl; exact hkj rfl
            have hsub_v := P.line_sub (Ne.symm hki) (v.1 0)
            have hsub_w := P.line_sub (Ne.symm hki) (w₀ 0)
            have hratio : (P.line i (v.1 0) - P.line k (v.1 0)) * (P.line i (w₀ 0) - P.line k (w₀ 0)) ≥ 0 := by
              have hprod : ((v.1 0 - (P.pt i k) 0) * dir) * ((w₀ 0 - (P.pt i k) 0) * dir) ≥ 0 := by
                by_cases hkH : k ∈ Hits
                · have hle := hmin_le k hkH
                  have hlt_k := (Finset.mem_filter.mp hkH).2.2.2
                  exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
                · have hnot_pos : ((P.pt i k) 0 - v.1 0) * dir ≤ 0 := le_of_not_gt fun hpos =>
                    hkH (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki, hkj, hpos⟩)
                  exact mul_nonneg (by linarith) (by linarith)
              have heq_p : (P.line i (v.1 0) - P.line k (v.1 0)) * (P.line i (w₀ 0) - P.line k (w₀ 0)) =
                  (P.m i - P.m k) ^ 2 * (((v.1 0 - (P.pt i k) 0) * dir) * ((w₀ 0 - (P.pt i k) 0) * dir)) := by
                rw [hsub_v, hsub_w]
                linear_combination (P.m i - P.m k) ^ 2 * (v.1 0 - (P.pt i k) 0) * (w₀ 0 - (P.pt i k) 0) * (1 - hdir_sq)
              rw [heq_p]; exact mul_nonneg (sq_nonneg _) hprod
            rw [hw₀_y]
            cases hσk : σ k <;> simp only [hσk, Bool.false_eq_true, ↓reduceIte] at hv_cl_k ⊢
            · have hlt_v : P.line i (v.1 0) < P.line k (v.1 0) := lt_of_le_of_ne (by linarith) hk_v_ne.symm
              nlinarith
            · have hlt_v : P.line k (v.1 0) < P.line i (v.1 0) := lt_of_le_of_ne (by linarith) hk_v_ne
              nlinarith
      let w₀' : P.A.cellVertices σ := ⟨w₀, hw₀_cl, P.pt_card (Ne.symm hk₀i)⟩
      have hw₀_ne : w₀' ≠ v := fun heq => by
        have h0 : w₀ 0 = v.1 0 := congrArg (fun z : P.A.cellVertices σ => z.1 0) heq
        rw [h0, sub_self, zero_mul] at ht₀_pos; exact lt_irrefl _ ht₀_pos
      refine ⟨w₀', ⟨hw₀_ne, P.pt_on_i i k₀⟩, fun w ⟨hwv, hwi⟩ => ?_⟩
      by_contra hww₀
      have hw_pos := hw_dir w hwv hwi
      have hww₀_xne := P.hx_inj w.1 w₀ w.2.2 (P.pt_card (Ne.symm hk₀i)) (fun h => hww₀ (Subtype.ext h))
      rcases lt_or_gt_of_ne (show (w.1 0 - v.1 0) * dir ≠ (w₀ 0 - v.1 0) * dir by
          intro h; apply hww₀_xne; have := mul_right_cancel₀ hdir_ne h; linarith) with hlt | hgt
      · exact P.no_three_on_line v w w₀' (by rw [hth_ij]; simp) hwi (P.pt_on_i i k₀) (by
          have : (w.1 0 - v.1 0) * (w₀ 0 - w.1 0) =
              ((w.1 0 - v.1 0) * dir) * (((w₀ 0 - v.1 0) * dir) - ((w.1 0 - v.1 0) * dir)) := by
            linear_combination (w.1 0 - v.1 0) * (w₀ 0 - w.1 0) * (1 - hdir_sq)
          rw [this]; exact mul_pos hw_pos (by linarith))
      · exact P.no_three_on_line v w₀' w (by rw [hth_ij]; simp) (P.pt_on_i i k₀) hwi (by
          have : (w₀ 0 - v.1 0) * (w.1 0 - w₀ 0) =
              ((w₀ 0 - v.1 0) * dir) * (((w.1 0 - v.1 0) * dir) - ((w₀ 0 - v.1 0) * dir)) := by
            linear_combination (w₀ 0 - v.1 0) * (w.1 0 - w₀ 0) * (1 - hdir_sq)
          rw [this]; exact mul_pos ht₀_pos (by linarith))
    obtain ⟨w₁, ⟨hw₁_ne, hw₁_i⟩, hw₁_uniq⟩ := hon_line p.1 p.2 hne_p hv_th
    obtain ⟨w₂, ⟨hw₂_ne, hw₂_j⟩, hw₂_uniq⟩ := hon_line p.2 p.1 hne_p.symm (by rw [hv_th, Finset.pair_comm])
    have hw₁₂_ne : w₁ ≠ w₂ := fun heq => by
      subst heq
      have hsub : P.A.through v.1 ⊆ P.A.through w₁.1 := by
        rw [hv_th]; intro k hk; rw [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> assumption
      exact hw₁_ne (Subtype.ext (simple_through_inj P.hS v.2.2 hsub)).symm
    have hnbr_eq : (P.A.cellGraph σ).neighborFinset v = {w₁, w₂} := by
      ext w; rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      unfold Arrangement.cellGraph; rw [SimpleGraph.fromRel_adj]
      constructor
      · rintro ⟨hvw, hcard | hcard⟩
        · have h1 : (P.A.through v.1 ∩ P.A.through w.1).card = 1 := by omega
          obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h1
          have hkm : k ∈ P.A.through v.1 ∩ P.A.through w.1 := by rw [hk]; simp
          have hkv := (Finset.mem_inter.mp hkm).1; have hkw := (Finset.mem_inter.mp hkm).2
          rw [hv_th, Finset.mem_insert, Finset.mem_singleton] at hkv
          rcases hkv with rfl | rfl
          · exact Or.inl (hw₁_uniq w ⟨hvw.symm, hkw⟩)
          · exact Or.inr (hw₂_uniq w ⟨hvw.symm, hkw⟩)
        · have h1 : (P.A.through w.1 ∩ P.A.through v.1).card = 1 := by omega
          obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h1
          have hkm : k ∈ P.A.through w.1 ∩ P.A.through v.1 := by rw [hk]; simp
          have hkw := (Finset.mem_inter.mp hkm).1; have hkv := (Finset.mem_inter.mp hkm).2
          rw [hv_th, Finset.mem_insert, Finset.mem_singleton] at hkv
          rcases hkv with rfl | rfl
          · exact Or.inl (hw₁_uniq w ⟨hvw.symm, hkw⟩)
          · exact Or.inr (hw₂_uniq w ⟨hvw.symm, hkw⟩)
      · rintro (hw | hw)
        · rw [hw]
          refine ⟨hw₁_ne.symm, Or.inl ?_⟩
          have hinter : P.A.through v.1 ∩ P.A.through w₁.1 = {p.1} := by
            ext k; simp only [Finset.mem_inter, hv_th, Finset.mem_insert, Finset.mem_singleton]
            refine ⟨by rintro ⟨hk1 | hk2, hkw⟩; exact hk1; exfalso; rw [hk2] at hkw; exact hw₁_ne (Subtype.ext (simple_through_inj P.hS v.2.2
              (by rw [hv_th]; intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption))).symm,
              by rintro rfl; exact ⟨Or.inl rfl, hw₁_i⟩⟩
          rw [hinter, Finset.card_singleton]
        · rw [hw]
          refine ⟨hw₂_ne.symm, Or.inl ?_⟩
          have hinter : P.A.through v.1 ∩ P.A.through w₂.1 = {p.2} := by
            ext k; simp only [Finset.mem_inter, hv_th, Finset.mem_insert, Finset.mem_singleton]
            refine ⟨by rintro ⟨hk1 | hk2, hkw⟩; exfalso; rw [hk1] at hkw; exact hw₂_ne (Subtype.ext (simple_through_inj P.hS v.2.2
              (by rw [hv_th]; intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption))).symm; exact hk2,
              by rintro rfl; exact ⟨Or.inr rfl, hw₂_j⟩⟩
          rw [hinter, Finset.card_singleton]
    rw [hnbr_eq, Finset.card_pair hw₁₂_ne]
  have hconn : (P.A.cellGraph σ).Connected := by
    obtain ⟨R, hR⟩ := hB.2.exists_norm_le
    have hbdd_below : ∃ B : ℝ, ∀ x ∈ P.A.region σ, B ≤ x 0 :=
      ⟨-R, fun x hx => by
        have h1 := hR x hx
        have h2 : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin 2)
        linarith [neg_abs_le (x 0)]⟩
    obtain ⟨p_min, hp_min, hσ_right⟩ := P.exists_rightCell_of_bdd_below hB.1 hbdd_below
    let v_min : P.A.cellVertices σ :=
      ⟨P.pt p_min.1 p_min.2, by rw [hσ_right]; exact P.pt_mem_closed_quad hp_min _ _,
        P.pt_card (P.pair_ne hp_min)⟩
    have hv_min_le : ∀ w : P.A.cellVertices σ, v_min.1 0 ≤ w.1 0 := fun w =>
      (P.rightCell_xmin hp_min (by rw [← hσ_right]; exact w.2.1)).1
    have hreach_min : ∀ v : P.A.cellVertices σ, (P.A.cellGraph σ).Reachable v v_min := by
      intro v
      let rank : P.A.cellVertices σ → ℕ := fun u =>
        (Finset.univ.filter fun w : P.A.cellVertices σ => w.1 0 < u.1 0).card
      suffices ∀ r : ℕ, ∀ u : P.A.cellVertices σ, rank u ≤ r → (P.A.cellGraph σ).Reachable u v_min by
        exact this (rank v) v (le_refl _)
      intro r
      induction r with
      | zero =>
        intro u hu
        have heq : u = v_min := by
          by_contra hne
          have hlt : v_min.1 0 < u.1 0 :=
            lt_of_le_of_ne (hv_min_le u)
              (P.hx_inj v_min.1 u.1 v_min.2.2 u.2.2 (fun h => hne (Subtype.ext h).symm))
          have hpos : 0 < rank u :=
            Finset.card_pos.mpr ⟨v_min, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
          omega
        subst heq; exact SimpleGraph.Reachable.refl _
      | succ r ih =>
        intro u hu
        by_cases huv : u = v_min
        · subst huv; exact SimpleGraph.Reachable.refl _
        · obtain ⟨q, hqP, hu_eq⟩ := P.vertex_mem_pairs u.2.2
          have hσ_cases := (P.vertex_of_quad hqP σ).mp (by rw [← hu_eq]; exact u.2)
          have hnot_right : σ ≠ P.rightCell q := by
            intro hR'
            have hle_u := (P.rightCell_xmin hqP (by rw [← hR']; exact v_min.2.1)).1
            have hle_v := hv_min_le u; rw [← hu_eq] at hle_u
            exact P.hx_inj u.1 v_min.1 u.2.2 v_min.2.2 (fun h => huv (Subtype.ext h)) (le_antisymm hle_u hle_v)
          have hex_left_nbr : ∃ w : P.A.cellVertices σ, (P.A.cellGraph σ).Adj u w ∧ w.1 0 < u.1 0 := by
            obtain ⟨w₁, w₂, hw₁₂, hnbrs⟩ := Finset.card_eq_two.mp (hdeg2 u)
            have hadj1 : (P.A.cellGraph σ).Adj u w₁ := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hnbrs]; simp)
            have hadj2 : (P.A.cellGraph σ).Adj u w₂ := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hnbrs]; simp)
            by_cases h1 : w₁.1 0 < u.1 0
            · exact ⟨w₁, hadj1, h1⟩
            · by_cases h2 : w₂.1 0 < u.1 0
              · exact ⟨w₂, hadj2, h2⟩
              · exfalso
                have hgt1 : u.1 0 < w₁.1 0 :=
                  lt_of_le_of_ne (le_of_not_gt h1) (P.hx_inj u.1 w₁.1 u.2.2 w₁.2.2 (fun h => hadj1.ne (Subtype.ext h)))
                have hgt2 : u.1 0 < w₂.1 0 :=
                  lt_of_le_of_ne (le_of_not_gt h2) (P.hx_inj u.1 w₂.1 u.2.2 w₂.2.2 (fun h => hadj2.ne (Subtype.ext h)))
                have hu_th : P.A.through u.1 = {q.1, q.2} := by rw [hu_eq]; exact P.pt_through (P.pair_ne hqP)
                have hne_q := P.pair_ne hqP; have hlt_mq := P.pair_lt hqP
                have hshare : ∀ w : P.A.cellVertices σ, (P.A.cellGraph σ).Adj u w →
                    q.1 ∈ P.A.through w.1 ∨ q.2 ∈ P.A.through w.1 := by
                  intro w hadj; unfold Arrangement.cellGraph at hadj; rw [SimpleGraph.fromRel_adj] at hadj
                  have h1' : (P.A.through u.1 ∩ P.A.through w.1).card = 1 := by
                    rcases hadj.2 with h | h; omega; rw [Finset.inter_comm] at h; omega
                  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h1'
                  have hkm : k ∈ P.A.through u.1 ∩ P.A.through w.1 := by rw [hk]; simp
                  have hku := (Finset.mem_inter.mp hkm).1; have hkw := (Finset.mem_inter.mp hkm).2
                  rw [hu_th, Finset.mem_insert, Finset.mem_singleton] at hku
                  rcases hku with rfl | rfl; exact Or.inl hkw; exact Or.inr hkw
                have hno3 : ∀ ln : Fin n, ln ∈ P.A.through u.1 →
                    ¬ (ln ∈ P.A.through w₁.1 ∧ ln ∈ P.A.through w₂.1) := by
                  intro ln hln ⟨hw1l, hw2l⟩
                  have hne12_x := P.hx_inj w₁.1 w₂.1 w₁.2.2 w₂.2.2 (fun h => hw₁₂ (Subtype.ext h))
                  rcases lt_or_gt_of_ne hne12_x with h12 | h21
                  · exact P.no_three_on_line u w₁ w₂ hln hw1l hw2l (mul_pos (by linarith) (by linarith))
                  · exact P.no_three_on_line u w₂ w₁ hln hw2l hw1l (mul_pos (by linarith) (by linarith))
                have hex_on1 : ∃ w : P.A.cellVertices σ, q.1 ∈ P.A.through w.1 ∧ u.1 0 < w.1 0 := by
                  rcases hshare w₁ hadj1 with h11 | h12
                  · exact ⟨w₁, h11, hgt1⟩
                  · rcases hshare w₂ hadj2 with h21 | h22
                    · exact ⟨w₂, h21, hgt2⟩
                    · exact False.elim (hno3 q.2 (by rw [hu_th]; simp) ⟨h12, h22⟩)
                have hex_on2 : ∃ w : P.A.cellVertices σ, q.2 ∈ P.A.through w.1 ∧ u.1 0 < w.1 0 := by
                  rcases hshare w₁ hadj1 with h11 | h12
                  · rcases hshare w₂ hadj2 with h21 | h22
                    · exact False.elim (hno3 q.1 (by rw [hu_th]; simp) ⟨h11, h21⟩)
                    · exact ⟨w₂, h22, hgt2⟩
                  · exact ⟨w₁, h12, hgt1⟩
                obtain ⟨wa, hwa1, hwa_gt⟩ := hex_on1
                obtain ⟨wb, hwb2, hwb_gt⟩ := hex_on2
                have hσq2 : σ q.2 = false := by
                  have hwa_y := (P.mem_through_iff q.1 wa.1).mp hwa1
                  have hwa_cl := (P.mem_closed_iff σ wa.1).mp wa.2.1 q.2
                  have hsub := P.line_sub hne_q (wa.1 0)
                  rw [← hu_eq] at hsub
                  have hlt_y : wa.1 1 < P.line q.2 (wa.1 0) := by rw [hwa_y]; nlinarith
                  cases hσ2 : σ q.2; rfl; simp only [hσ2, ↓reduceIte] at hwa_cl; linarith
                have hσq1 : σ q.1 = true := by
                  have hwb_y := (P.mem_through_iff q.2 wb.1).mp hwb2
                  have hwb_cl := (P.mem_closed_iff σ wb.1).mp wb.2.1 q.1
                  have hsub := P.line_sub hne_q (wb.1 0)
                  rw [← hu_eq] at hsub
                  have hlt_y : P.line q.1 (wb.1 0) < wb.1 1 := by rw [hwb_y]; nlinarith
                  cases hσ1 : σ q.1; simp only [hσ1, Bool.false_eq_true, ↓reduceIte] at hwb_cl; linarith; rfl
                rcases hσ_cases with hL | hR | hB' | hA'
                · have := congrFun hL q.1; simp [leftCell, quadCell, hσq1] at this
                · exact hnot_right hR
                · have := congrFun hB' q.1; simp [belowCell, quadCell, hσq1] at this
                · have := congrFun hA' q.2; simp [aboveCell, quadCell, hne_q.symm, hσq2] at this
          obtain ⟨w, hadj_uw, hw_lt⟩ := hex_left_nbr
          have hrank_lt : rank w < rank u := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_lt⟩,
                fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩
            · intro z hz
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.trans hw_lt⟩
          exact (SimpleGraph.Adj.reachable hadj_uw).trans (ih w (by omega))
    exact @SimpleGraph.Connected.mk _ _ (fun u v => (hreach_min u).trans (hreach_min v).symm) ⟨v_min⟩
  exact two_mul_diam_le_card_of_two_regular (P.A.cellGraph σ) hconn hdeg2

private abbrev Side := {p : Fin n × Fin n // p ∈ P.Pairs} × Bool

private noncomputable def sideCell (s : P.Side) : Fin n → Bool :=
  if s.2 then P.aboveCell s.1.1 else P.belowCell s.1.1

private lemma line_crossings_ne (i : Fin n) :
    (P.Pairs.filter fun p => p.1 = i ∨ p.2 = i).Nonempty := by
  have hn := P.hn
  let j : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
  have hij : i ≠ j := fun heq => by
    have hv : i.1 = (i.1 + 1) % n := congrArg Fin.val heq
    by_cases hlast : i.1 + 1 < n
    · rw [Nat.mod_eq_of_lt hlast] at hv; omega
    · have : i.1 + 1 = n := by omega
      rw [this, Nat.mod_self] at hv; omega
  rcases lt_or_gt_of_ne (fun h => hij (P.m_inj h)) with hlt | hgt
  · exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Or.inl rfl⟩⟩
  · exact ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Or.inr rfl⟩⟩

private lemma exists_left_ext (i : Fin n) : ∃ s : P.Side,
    (s.1.1.1 = i ∨ s.1.1.2 = i) ∧
    (s.2 = decide (s.1.1.1 = i)) ∧
    (∃ k : Fin (n + 1), P.sideCell s = P.LCell k ∧
      k.1 = (Finset.univ.filter fun r => P.m i < P.m r).card + (if s.2 then 1 else 0)) := by
  let Ci := P.Pairs.filter fun p => p.1 = i ∨ p.2 = i
  let xCi := Ci.image fun p => (P.pt p.1 p.2) 0
  obtain ⟨p, hpC, hmin_eq⟩ := Finset.mem_image.mp (Finset.min'_mem xCi ((P.line_crossings_ne i).image _))
  have hpP : p ∈ P.Pairs := (Finset.mem_filter.mp hpC).1
  have hp_on : p.1 = i ∨ p.2 = i := (Finset.mem_filter.mp hpC).2
  have hmin_le : ∀ q ∈ Ci, (P.pt p.1 p.2) 0 ≤ (P.pt q.1 q.2) 0 := fun q hqC => by
    rw [hmin_eq]; exact Finset.min'_le xCi _ (Finset.mem_image_of_mem _ hqC)
  let v := P.pt p.1 p.2
  have hne_p := P.pair_ne hpP; have hlt_mp := P.pair_lt hpP
  have hvi : v 1 = P.line i (v 0) := by
    rcases hp_on with h1 | h2
    · rw [← h1]; exact (P.mem_through_iff p.1 v).mp (P.pt_on_i p.1 p.2)
    · rw [← h2]; exact (P.mem_through_iff p.2 v).mp (P.pt_on_j hne_p)
  have hsign_const : ∀ k : Fin n, k ≠ p.1 → k ≠ p.2 → (P.line k (v 0) < v 1 ↔ P.m i < P.m k) := by
    intro k hk1 hk2
    have hki : k ≠ i := by rcases hp_on with rfl | rfl <;> assumption
    have hsub_v := P.line_sub hki (v 0)
    have hv_le_pt : v 0 ≤ (P.pt k i) 0 := by
      rcases lt_or_gt_of_ne (fun h => hki (P.m_inj h)) with hlt | hgt
      · exact hmin_le (k, i) (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Or.inr rfl⟩)
      · have hle := hmin_le (i, k) (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Or.inl rfl⟩)
        simpa [P.pt_symm hki.symm] using hle
    have hpt_ne : v 0 ≠ (P.pt k i) 0 := by
      apply P.hx_inj v (P.pt k i) (P.pt_card hne_p) (P.pt_card hki)
      intro heq
      have hmem : k ∈ P.A.through v := by rw [heq]; exact P.pt_on_i k i
      rw [P.pt_through hne_p, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl; exact hk1 rfl; exact hk2 rfl
    have hv_lt_pt : v 0 < (P.pt k i) 0 := lt_of_le_of_ne hv_le_pt hpt_ne
    rw [hvi]; exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  let b : Bool := decide (p.1 = i)
  let r_i : ℕ := (Finset.univ.filter fun r => P.m i < P.m r).card
  have hr_lt : r_i < n := by
    have hss : (Finset.univ.filter fun r => P.m i < P.m r) ⊂ Finset.univ := by
      rw [Finset.ssubset_univ_iff]; intro hall
      have : i ∈ Finset.univ.filter (fun r => P.m i < P.m r) := by rw [hall]; exact Finset.mem_univ _
      exact lt_irrefl _ (Finset.mem_filter.mp this).2
    exact (Finset.card_lt_card hss).trans_eq (by rw [Finset.card_univ, Fintype.card_fin])
  let k_val : ℕ := r_i + (if b then 1 else 0)
  have hk_lt : k_val < n + 1 := by dsimp [k_val]; split_ifs <;> omega
  refine ⟨(⟨p, hpP⟩, b), hp_on, rfl, ⟨k_val, hk_lt⟩, ?_, rfl⟩
  have hcard_lt_iff : ∀ a c_idx : Fin n,
      (Finset.univ.filter fun j => P.m a < P.m j).card < (Finset.univ.filter fun j => P.m c_idx < P.m j).card ↔
        P.m c_idx < P.m a := by
    intro a c_idx; constructor
    · intro hlt; by_contra hge
      have hsub : (Finset.univ.filter fun j => P.m c_idx < P.m j) ⊆ (Finset.univ.filter fun j => P.m a < P.m j) :=
        fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt (le_of_not_gt hge) (Finset.mem_filter.mp hj).2⟩
      have := Finset.card_le_card hsub; omega
    · intro hlt; apply Finset.card_lt_card; rw [Finset.ssubset_iff_of_subset]
      · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩
      · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt.trans (Finset.mem_filter.mp hj).2⟩
  funext r
  dsimp only [v] at hsign_const
  by_cases h1 : p.1 = i
  · have hb : b = true := decide_eq_true h1
    simp only [sideCell, hb, ↓reduceIte, aboveCell, quadCell, LCell, k_val]
    by_cases hr1 : r = p.1
    · subst hr1; simp only [↓reduceIte, h1]; symm; rw [decide_eq_true_eq]; omega
    · by_cases hr2 : r = p.2
      · subst hr2; simp only [hr1, ↓reduceIte]; symm; rw [decide_eq_true_eq]
        have hlt_r : (Finset.univ.filter fun j => P.m p.2 < P.m j).card < r_i := by
          dsimp only [r_i]; rw [← h1]; exact (hcard_lt_iff p.2 p.1).mpr hlt_mp
        omega
      · simp only [hr1, hr2, ↓reduceIte, hsign_const r hr1 hr2]
        by_cases hlt_m : P.m i < P.m r
        · rw [decide_eq_true hlt_m]; symm; rw [decide_eq_true_eq]
          have := (hcard_lt_iff r i).mpr hlt_m; omega
        · rw [decide_eq_false hlt_m]; symm; rw [decide_eq_false_iff_not, not_lt]
          have hne_ri : r ≠ i := by rw [← h1]; exact hr1
          have := (hcard_lt_iff i r).mpr (lt_of_le_of_ne (le_of_not_gt hlt_m) (fun h => hne_ri (P.m_inj h)))
          omega
  · have h2 : p.2 = i := hp_on.resolve_left h1
    have hb : b = false := decide_eq_false h1
    simp only [sideCell, hb, Bool.false_eq_true, ↓reduceIte, belowCell, quadCell, LCell, k_val, add_zero]
    by_cases hr1 : r = p.1
    · subst hr1; simp only [↓reduceIte]; symm; rw [decide_eq_false_iff_not, not_lt]
      exact le_of_lt ((hcard_lt_iff i p.1).mpr (by rw [← h2]; exact hlt_mp))
    · by_cases hr2 : r = p.2
      · subst hr2; simp only [h2, ↓reduceIte, ite_self]; symm; rw [decide_eq_false_iff_not, not_lt]
      · simp only [hr1, hr2, ↓reduceIte, hsign_const r hr1 hr2]
        by_cases hlt_m : P.m i < P.m r
        · rw [decide_eq_true hlt_m]; symm; rw [decide_eq_true_eq]; exact (hcard_lt_iff r i).mpr hlt_m
        · rw [decide_eq_false hlt_m]; symm; rw [decide_eq_false_iff_not, not_lt]
          have hne_ri : r ≠ i := by rw [← h2]; exact hr2
          exact le_of_lt ((hcard_lt_iff i r).mpr (lt_of_le_of_ne (le_of_not_gt hlt_m) (fun h => hne_ri (P.m_inj h))))

private lemma exists_right_ext (i : Fin n) : ∃ s : P.Side,
    (s.1.1.1 = i ∨ s.1.1.2 = i) ∧
    (s.2 = decide (s.1.1.2 = i)) ∧
    (∃ k : Fin (n + 1), P.sideCell s = P.RCell k) := by
  let Ci := P.Pairs.filter fun p => p.1 = i ∨ p.2 = i
  let xCi := Ci.image fun p => (P.pt p.1 p.2) 0
  obtain ⟨p, hpC, hmax_eq⟩ := Finset.mem_image.mp (Finset.max'_mem xCi ((P.line_crossings_ne i).image _))
  have hpP : p ∈ P.Pairs := (Finset.mem_filter.mp hpC).1
  have hp_on : p.1 = i ∨ p.2 = i := (Finset.mem_filter.mp hpC).2
  have hmax_ge : ∀ q ∈ Ci, (P.pt q.1 q.2) 0 ≤ (P.pt p.1 p.2) 0 := fun q hqC => by
    rw [hmax_eq]; exact Finset.le_max' xCi _ (Finset.mem_image_of_mem _ hqC)
  let v := P.pt p.1 p.2
  have hne_p := P.pair_ne hpP; have hlt_mp := P.pair_lt hpP
  have hvi : v 1 = P.line i (v 0) := by
    rcases hp_on with h1 | h2
    · rw [← h1]; exact (P.mem_through_iff p.1 v).mp (P.pt_on_i p.1 p.2)
    · rw [← h2]; exact (P.mem_through_iff p.2 v).mp (P.pt_on_j hne_p)
  have hsign_const : ∀ k : Fin n, k ≠ p.1 → k ≠ p.2 → (P.line k (v 0) < v 1 ↔ P.m k < P.m i) := by
    intro k hk1 hk2
    have hki : k ≠ i := by rcases hp_on with rfl | rfl <;> assumption
    have hsub_v := P.line_sub hki (v 0)
    have hpt_le_v : (P.pt k i) 0 ≤ v 0 := by
      rcases lt_or_gt_of_ne (fun h => hki (P.m_inj h)) with hlt | hgt
      · exact hmax_ge (k, i) (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Or.inr rfl⟩)
      · have hge := hmax_ge (i, k) (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Or.inl rfl⟩)
        simpa [P.pt_symm hki.symm] using hge
    have hpt_ne : v 0 ≠ (P.pt k i) 0 := by
      apply P.hx_inj v (P.pt k i) (P.pt_card hne_p) (P.pt_card hki)
      intro heq
      have hmem : k ∈ P.A.through v := by rw [heq]; exact P.pt_on_i k i
      rw [P.pt_through hne_p, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl; exact hk1 rfl; exact hk2 rfl
    have hpt_lt_v : (P.pt k i) 0 < v 0 := lt_of_le_of_ne hpt_le_v hpt_ne.symm
    rw [hvi]; exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  let b : Bool := decide (p.2 = i)
  let r_i : ℕ := (Finset.univ.filter fun r => P.m r < P.m i).card
  have hr_lt : r_i < n := by
    have hss : (Finset.univ.filter fun r => P.m r < P.m i) ⊂ Finset.univ := by
      rw [Finset.ssubset_univ_iff]; intro hall
      have : i ∈ Finset.univ.filter (fun r => P.m r < P.m i) := by rw [hall]; exact Finset.mem_univ _
      exact lt_irrefl _ (Finset.mem_filter.mp this).2
    exact (Finset.card_lt_card hss).trans_eq (by rw [Finset.card_univ, Fintype.card_fin])
  let k_val : ℕ := r_i + (if b then 1 else 0)
  have hk_lt : k_val < n + 1 := by dsimp [k_val]; split_ifs <;> omega
  refine ⟨(⟨p, hpP⟩, b), hp_on, rfl, ⟨k_val, hk_lt⟩, ?_⟩
  have hcard_lt_iff : ∀ a c_idx : Fin n,
      (Finset.univ.filter fun j => P.m j < P.m a).card < (Finset.univ.filter fun j => P.m j < P.m c_idx).card ↔
        P.m a < P.m c_idx := by
    intro a c_idx; constructor
    · intro hlt; by_contra hge
      have hsub : (Finset.univ.filter fun j => P.m j < P.m c_idx) ⊆ (Finset.univ.filter fun j => P.m j < P.m a) :=
        fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hj).2 (le_of_not_gt hge)⟩
      have := Finset.card_le_card hsub; omega
    · intro hlt; apply Finset.card_lt_card; rw [Finset.ssubset_iff_of_subset]
      · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩
      · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.trans hlt⟩
  funext r
  dsimp only [v] at hsign_const
  by_cases h2 : p.2 = i
  · have hb : b = true := decide_eq_true h2
    simp only [sideCell, hb, ↓reduceIte, aboveCell, quadCell, RCell, k_val]
    by_cases hr1 : r = p.1
    · subst hr1; simp only [↓reduceIte]; symm; rw [decide_eq_true_eq]
      have hlt_r : (Finset.univ.filter fun j => P.m j < P.m p.1).card < r_i := by
        dsimp only [r_i]; rw [← h2]; exact (hcard_lt_iff p.1 p.2).mpr hlt_mp
      omega
    · by_cases hr2 : r = p.2
      · subst hr2; simp only [h2, ↓reduceIte, ite_self]; symm; rw [decide_eq_true_eq]; dsimp only [r_i]; omega
      · simp only [hr1, hr2, ↓reduceIte, hsign_const r hr1 hr2]
        by_cases hlt_m : P.m r < P.m i
        · rw [decide_eq_true hlt_m]; symm; rw [decide_eq_true_eq]
          have := (hcard_lt_iff r i).mpr hlt_m; omega
        · rw [decide_eq_false hlt_m]; symm; rw [decide_eq_false_iff_not, not_lt]
          have hne_ri : r ≠ i := by rw [← h2]; exact hr2
          have := (hcard_lt_iff i r).mpr (lt_of_le_of_ne (le_of_not_gt hlt_m) (fun h => hne_ri (P.m_inj h.symm)))
          omega
  · have h1 : p.1 = i := hp_on.resolve_right h2
    have hb : b = false := decide_eq_false h2
    simp only [sideCell, hb, Bool.false_eq_true, ↓reduceIte, belowCell, quadCell, RCell, k_val, add_zero]
    by_cases hr1 : r = p.1
    · subst hr1; simp only [↓reduceIte, h1]; symm; rw [decide_eq_false_iff_not, not_lt]
    · by_cases hr2 : r = p.2
      · subst hr2; simp only [hr1, ↓reduceIte]; symm; rw [decide_eq_false_iff_not, not_lt]
        exact le_of_lt ((hcard_lt_iff i p.2).mpr (by rw [← h1]; exact hlt_mp))
      · simp only [hr1, hr2, ↓reduceIte, hsign_const r hr1 hr2]
        by_cases hlt_m : P.m r < P.m i
        · rw [decide_eq_true hlt_m]; symm; rw [decide_eq_true_eq]; exact (hcard_lt_iff r i).mpr hlt_m
        · rw [decide_eq_false hlt_m]; symm; rw [decide_eq_false_iff_not, not_lt]
          have hne_ri : r ≠ i := by rw [← h1]; exact hr1
          exact le_of_lt ((hcard_lt_iff i r).mpr (lt_of_le_of_ne (le_of_not_gt hlt_m) (fun h => hne_ri (P.m_inj h.symm))))

private lemma unbdd_side_ge :
    2 * (n - 1) ≤ (Finset.univ.filter fun s : P.Side => ¬ P.A.IsBoundedCell (P.sideCell s)).card := by
  let sL : Fin n → P.Side := fun i => (P.exists_left_ext i).choose
  let sR : Fin n → P.Side := fun i => (P.exists_right_ext i).choose
  have hsL_inj : Function.Injective sL := by
    intro i₁ i₂ heq
    have h1 := (P.exists_left_ext i₁).choose_spec; have h2 := (P.exists_left_ext i₂).choose_spec
    have hp_eq : (sL i₁).1 = (sL i₂).1 := congrArg Prod.fst heq
    have hb_eq : (sL i₁).2 = (sL i₂).2 := congrArg Prod.snd heq
    by_cases h11 : (sL i₁).1.1.1 = i₁
    · have hb1 : (sL i₁).2 = true := h1.2.1.trans (decide_eq_true h11)
      have h21 : (sL i₂).1.1.1 = i₂ := of_decide_eq_true (h2.2.1.symm.trans (hb_eq.symm.trans hb1))
      rw [← h11, ← h21, hp_eq]
    · have h12 : (sL i₁).1.1.2 = i₁ := h1.1.resolve_left h11
      have hb1 : (sL i₁).2 = false := h1.2.1.trans (decide_eq_false h11)
      have h21 : (sL i₂).1.1.1 ≠ i₂ := of_decide_eq_false (h2.2.1.symm.trans (hb_eq.symm.trans hb1))
      have h22 : (sL i₂).1.1.2 = i₂ := h2.1.resolve_left h21
      rw [← h12, ← h22, hp_eq]
  have hsR_inj : Function.Injective sR := by
    intro i₁ i₂ heq
    have h1 := (P.exists_right_ext i₁).choose_spec; have h2 := (P.exists_right_ext i₂).choose_spec
    have hp_eq : (sR i₁).1 = (sR i₂).1 := congrArg Prod.fst heq
    have hb_eq : (sR i₁).2 = (sR i₂).2 := congrArg Prod.snd heq
    by_cases h12 : (sR i₁).1.1.2 = i₁
    · have hb1 : (sR i₁).2 = true := h1.2.1.trans (decide_eq_true h12)
      have h22 : (sR i₂).1.1.2 = i₂ := of_decide_eq_true (h2.2.1.symm.trans (hb_eq.symm.trans hb1))
      rw [← h12, ← h22, hp_eq]
    · have h11 : (sR i₁).1.1.1 = i₁ := h1.1.resolve_right h12
      have hb1 : (sR i₁).2 = false := h1.2.1.trans (decide_eq_false h12)
      have h22 : (sR i₂).1.1.2 ≠ i₂ := of_decide_eq_false (h2.2.1.symm.trans (hb_eq.symm.trans hb1))
      have h21 : (sR i₂).1.1.1 = i₂ := h2.1.resolve_right h22
      rw [← h11, ← h21, hp_eq]
  let ImL : Finset P.Side := Finset.univ.image sL
  let ImR : Finset P.Side := Finset.univ.image sR
  have hImL_card : ImL.card = n := by rw [Finset.card_image_of_injective _ hsL_inj, Finset.card_univ, Fintype.card_fin]
  have hImR_card : ImR.card = n := by rw [Finset.card_image_of_injective _ hsR_inj, Finset.card_univ, Fintype.card_fin]
  have hnegm : Function.Injective (fun i => -P.m i) := fun _ _ h => P.m_inj (neg_inj.mp h)
  have hInter_le_two : (ImL ∩ ImR).card ≤ 2 := by
    have hn := P.hn
    obtain ⟨i_max, -, hi_max_uniq⟩ := rank_bij (fun i => -P.m i) hnegm 0 (by omega)
    obtain ⟨i_min, -, hi_min_uniq⟩ := rank_bij (fun i => -P.m i) hnegm (n - 1) (by omega)
    have hsub : ImL ∩ ImR ⊆ {sL i_max, sL i_min} := by
      intro s hs; rw [Finset.mem_inter] at hs
      obtain ⟨i₁, -, rfl⟩ := Finset.mem_image.mp hs.1
      obtain ⟨i₂, -, hLR_eq⟩ := Finset.mem_image.mp hs.2
      obtain ⟨k₁, hk₁_eq, hk₁_val⟩ := (P.exists_left_ext i₁).choose_spec.2.2
      obtain ⟨k₂, hk₂_eq⟩ := (P.exists_right_ext i₂).choose_spec.2.2
      change P.sideCell (sL i₁) = P.LCell k₁ at hk₁_eq
      change P.sideCell (sR i₂) = P.RCell k₂ at hk₂_eq
      have hk1_cases := P.LR_disj (by rw [← hk₁_eq, ← hLR_eq, hk₂_eq])
      rw [Finset.mem_insert, Finset.mem_singleton]
      have heq_neg : (Finset.univ.filter fun r => P.m i₁ < P.m r).card =
          (Finset.univ.filter fun r => -P.m r < -P.m i₁).card := by congr 1; ext r; simp [neg_lt_neg_iff]
      rcases hk1_cases with hk0 | hkn
      · left; exact congrArg sL (hi_max_uniq i₁ (by dsimp only; rw [← heq_neg]; split_ifs at hk₁_val <;> omega))
      · right
        have hlt_n : (Finset.univ.filter fun r => P.m i₁ < P.m r).card < n := by
          have hss : (Finset.univ.filter fun r => P.m i₁ < P.m r) ⊂ Finset.univ := by
            rw [Finset.ssubset_univ_iff]; intro hall
            have : i₁ ∈ Finset.univ.filter (fun r => P.m i₁ < P.m r) := by rw [hall]; exact Finset.mem_univ _
            exact lt_irrefl _ (Finset.mem_filter.mp this).2
          exact (Finset.card_lt_card hss).trans_eq (by rw [Finset.card_univ, Fintype.card_fin])
        exact congrArg sL (hi_min_uniq i₁ (by dsimp only; rw [← heq_neg]; split_ifs at hk₁_val <;> omega))
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hsub : ImL ∪ ImR ⊆ Finset.univ.filter fun s : P.Side => ¬ P.A.IsBoundedCell (P.sideCell s) := by
    intro s hs; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp hs with hsL | hsR
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hsL
      obtain ⟨k, hk, _⟩ := (P.exists_left_ext i).choose_spec.2.2
      rw [hk]; exact P.LCell_not_bdd k
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hsR
      obtain ⟨k, hk⟩ := (P.exists_right_ext i).choose_spec.2.2
      rw [hk]; exact P.RCell_not_bdd k
  have hunion := Finset.card_union_add_card_inter ImL ImR
  have hle := Finset.card_le_card hsub
  omega

private lemma planar_bound :
    (∑ σ ∈ Finset.univ.filter P.A.IsBoundedCell, P.A.cellDiam σ) ≤
      2 * (Finset.univ.filter P.A.IsBoundedCell).card := by
  let Bdd := Finset.univ.filter P.A.IsBoundedCell
  have hdouble : (∑ σ ∈ Bdd, (P.Pairs.filter fun p => P.pt p.1 p.2 ∈ P.A.cellVertices σ).card) =
      ∑ p ∈ P.Pairs, (Bdd.filter fun σ => P.pt p.1 p.2 ∈ P.A.cellVertices σ).card := by
    simp_rw [Finset.card_filter]; exact Finset.sum_comm
  have hper_pt : ∀ p ∈ P.Pairs,
      (Bdd.filter fun σ => P.pt p.1 p.2 ∈ P.A.cellVertices σ).card ≤
        (if P.A.IsBoundedCell (P.leftCell p) then 1 else 0) +
        (if P.A.IsBoundedCell (P.rightCell p) then 1 else 0) +
        (if P.A.IsBoundedCell (P.belowCell p) then 1 else 0) +
        (if P.A.IsBoundedCell (P.aboveCell p) then 1 else 0) := by
    intro p hp
    let S₄ : Finset (Fin n → Bool) :=
      (if P.A.IsBoundedCell (P.leftCell p) then {P.leftCell p} else ∅) ∪
      ((if P.A.IsBoundedCell (P.rightCell p) then {P.rightCell p} else ∅) ∪
      ((if P.A.IsBoundedCell (P.belowCell p) then {P.belowCell p} else ∅) ∪
      (if P.A.IsBoundedCell (P.aboveCell p) then {P.aboveCell p} else ∅)))
    have hsub : (Bdd.filter fun σ => P.pt p.1 p.2 ∈ P.A.cellVertices σ) ⊆ S₄ := by
      intro σ hσ; rw [Finset.mem_filter] at hσ
      have hσB := (Finset.mem_filter.mp hσ.1).2
      dsimp [S₄]
      rcases (P.vertex_of_quad hp σ).mp hσ.2 with rfl | rfl | rfl | rfl <;> simp [hσB]
    have hcard_le : S₄.card ≤
        (if P.A.IsBoundedCell (P.leftCell p) then 1 else 0) +
        (if P.A.IsBoundedCell (P.rightCell p) then 1 else 0) +
        (if P.A.IsBoundedCell (P.belowCell p) then 1 else 0) +
        (if P.A.IsBoundedCell (P.aboveCell p) then 1 else 0) := by
      dsimp [S₄]
      have h1 := Finset.card_union_le
        (if P.A.IsBoundedCell (P.leftCell p) then {P.leftCell p} else (∅ : Finset (Fin n → Bool)))
        ((if P.A.IsBoundedCell (P.rightCell p) then {P.rightCell p} else ∅) ∪
        ((if P.A.IsBoundedCell (P.belowCell p) then {P.belowCell p} else ∅) ∪
        (if P.A.IsBoundedCell (P.aboveCell p) then {P.aboveCell p} else ∅)))
      have h2 := Finset.card_union_le
        (if P.A.IsBoundedCell (P.rightCell p) then {P.rightCell p} else (∅ : Finset (Fin n → Bool)))
        ((if P.A.IsBoundedCell (P.belowCell p) then {P.belowCell p} else ∅) ∪
        (if P.A.IsBoundedCell (P.aboveCell p) then {P.aboveCell p} else ∅))
      have h3 := Finset.card_union_le
        (if P.A.IsBoundedCell (P.belowCell p) then {P.belowCell p} else (∅ : Finset (Fin n → Bool)))
        (if P.A.IsBoundedCell (P.aboveCell p) then {P.aboveCell p} else ∅)
      have hc : ∀ (Q : Prop) [Decidable Q] (a : Fin n → Bool),
          (if Q then ({a} : Finset (Fin n → Bool)) else ∅).card = if Q then 1 else 0 := fun Q _ a => by
        split_ifs <;> simp
      simp only [hc] at h1 h2 h3; omega
    exact (Finset.card_le_card hsub).trans hcard_le
  have hside_eq : (P.Pairs.filter fun p => P.A.IsBoundedCell (P.belowCell p)).card +
      (P.Pairs.filter fun p => P.A.IsBoundedCell (P.aboveCell p)).card =
      (Finset.univ.filter fun s : P.Side => P.A.IsBoundedCell (P.sideCell s)).card := by
    let S_lo : Finset P.Side := Finset.univ.filter fun s : P.Side => s.2 = false ∧ P.A.IsBoundedCell (P.sideCell s)
    let S_hi : Finset P.Side := Finset.univ.filter fun s : P.Side => s.2 = true ∧ P.A.IsBoundedCell (P.sideCell s)
    have hd : Disjoint S_lo S_hi := by
      rw [Finset.disjoint_left]; intro s h1 h2
      have hf := (Finset.mem_filter.mp h1).2.1; have ht := (Finset.mem_filter.mp h2).2.1
      rw [hf] at ht; exact Bool.noConfusion ht
    have hu : S_lo ∪ S_hi = Finset.univ.filter fun s : P.Side => P.A.IsBoundedCell (P.sideCell s) := by
      ext s; simp only [S_lo, S_hi, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases s.2 <;> simp
    have hc_lo : (P.Pairs.filter fun p => P.A.IsBoundedCell (P.belowCell p)).card = S_lo.card := by
      refine Finset.card_bij (fun p hp => (⟨p, (Finset.mem_filter.mp hp).1⟩, false)) ?_ ?_ ?_
      · intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, (Finset.mem_filter.mp hp).2⟩
      · intro p₁ _ p₂ _ h; exact congrArg (fun z : P.Side => z.1.1) h
      · intro s hs; have hsf := (Finset.mem_filter.mp hs).2.1; have hsb := (Finset.mem_filter.mp hs).2.2
        refine ⟨s.1.1, Finset.mem_filter.mpr ⟨s.1.2, by simpa [sideCell, hsf] using hsb⟩,
          Prod.ext (Subtype.ext rfl) hsf.symm⟩
    have hc_hi : (P.Pairs.filter fun p => P.A.IsBoundedCell (P.aboveCell p)).card = S_hi.card := by
      refine Finset.card_bij (fun p hp => (⟨p, (Finset.mem_filter.mp hp).1⟩, true)) ?_ ?_ ?_
      · intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, (Finset.mem_filter.mp hp).2⟩
      · intro p₁ _ p₂ _ h; exact congrArg (fun z : P.Side => z.1.1) h
      · intro s hs; have hst := (Finset.mem_filter.mp hs).2.1; have hsb := (Finset.mem_filter.mp hs).2.2
        refine ⟨s.1.1, Finset.mem_filter.mpr ⟨s.1.2, by simpa [sideCell, hst] using hsb⟩,
          Prod.ext (Subtype.ext rfl) hst.symm⟩
    rw [hc_lo, hc_hi, ← Finset.card_union_of_disjoint hd, hu]
  have hL_le_Bdd : (P.Pairs.filter fun p => P.A.IsBoundedCell (P.leftCell p)).card ≤ Bdd.card := by
    refine Finset.card_le_card_of_injOn P.leftCell ?_ ?_
    · intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
    · intro p₁ hp₁ p₂ hp₂ h; exact P.leftCell_inj (Finset.mem_filter.mp hp₁).1 (Finset.mem_filter.mp hp₂).1 h
  have hR_le_Bdd : (P.Pairs.filter fun p => P.A.IsBoundedCell (P.rightCell p)).card ≤ Bdd.card := by
    refine Finset.card_le_card_of_injOn P.rightCell ?_ ?_
    · intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
    · intro p₁ hp₁ p₂ hp₂ h; exact P.rightCell_inj (Finset.mem_filter.mp hp₁).1 (Finset.mem_filter.mp hp₂).1 h
  have hSide_total : (Finset.univ.filter fun s : P.Side => P.A.IsBoundedCell (P.sideCell s)).card +
      (Finset.univ.filter fun s : P.Side => ¬ P.A.IsBoundedCell (P.sideCell s)).card = 2 * P.Pairs.card := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_prod,
      Fintype.card_coe, Fintype.card_bool, mul_comm]
  have hsum_vert_le : (∑ σ ∈ Bdd, (P.Pairs.filter fun p => P.pt p.1 p.2 ∈ P.A.cellVertices σ).card) ≤ 4 * Bdd.card := by
    rw [hdouble]
    have h1 := Finset.sum_le_sum hper_pt
    simp only [Finset.sum_add_distrib, ← Finset.card_filter] at h1
    have hbdd_ge : P.Pairs.card ≤ Bdd.card + (n - 1) := P.bdd_card_ge
    have hunbdd := P.unbdd_side_ge
    omega
  have h2sum : 2 * (∑ σ ∈ Bdd, P.A.cellDiam σ) ≤ 4 * Bdd.card := by
    calc 2 * (∑ σ ∈ Bdd, P.A.cellDiam σ)
        = ∑ σ ∈ Bdd, 2 * P.A.cellDiam σ := Finset.mul_sum _ _ _
      _ ≤ ∑ σ ∈ Bdd, (P.Pairs.filter fun p => P.pt p.1 p.2 ∈ P.A.cellVertices σ).card :=
          Finset.sum_le_sum fun σ hσ => P.cell_diam_bound (Finset.mem_filter.mp hσ).2
      _ ≤ 4 * Bdd.card := hsum_vert_le
  change (∑ σ ∈ Bdd, P.A.cellDiam σ) ≤ 2 * Bdd.card
  omega

end PlanarNorm

end OMA.P_opg_average_diameter_of_a_bounded_cell_of_a_simple_arrangement_R1_H1

theorem OMA.solution :
    OMA.R_opg_average_diameter_of_a_bounded_cell_of_a_simple_arrangement_R1.H1 := by
  classical
  intro d n hd hn hcase A hS
  rcases hcase with rfl | hn_le
  · obtain ⟨A', hS', ha_pos, hx_inj, hsum, hcard⟩ :=
      OMA.P_opg_average_diameter_of_a_bounded_cell_of_a_simple_arrangement_R1_H1.exists_normalized_planar A hS
    rw [← hsum, ← hcard]
    let P : OMA.P_opg_average_diameter_of_a_bounded_cell_of_a_simple_arrangement_R1_H1.PlanarNorm n :=
      ⟨hn, A', hS', ha_pos, hx_inj⟩
    exact P.planar_bound
  · calc (∑ σ ∈ Finset.univ.filter A.IsBoundedCell, A.cellDiam σ)
        ≤ ∑ _σ ∈ Finset.univ.filter A.IsBoundedCell, d := by
          refine Finset.sum_le_sum fun σ hσ => ?_
          have hB := (Finset.mem_filter.mp hσ).2
          exact (OMA.P_opg_average_diameter_of_a_bounded_cell_of_a_simple_arrangement_R1_H1.cellDiam_le_two_of_le_add_two
            hd hn_le hS hB).trans hd
      _ = d * (Finset.univ.filter A.IsBoundedCell).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
