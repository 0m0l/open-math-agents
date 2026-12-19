import OMAReductions.R_opg_strong_colorability_R1_H1_R1

/-!
# Proof of `opg-strong-colorability.R1.H1.R1.H1`

Every connected finite graph `G` with `G.maxDegree = 2` (and `4 < |V|`) is strongly `4`-colorable:
for any partition of `V` into blocks of size at most `4`, there is a proper `4`-coloring of `G`
that is injective on every block.

Proof in two matching-union `2`-coloring steps:
1. Any finite connected graph `G` with `∀ v, G.degree v ≤ 2` admits a matching `M₁ ≤ G` covering
   all of `V` if `|V|` is even, or covering `V \ {v₀}` if `|V|` is odd, where `v₀` is either a
   vertex of degree `≤ 1` (path case) or any prescribed vertex (2-regular cycle case).
   In the odd 2-regular case, since `∑_x |B_x| = |V|` is odd, we choose `v₀` inside a block `B₀`
   of odd cardinality `≤ 3`.
2. Inside each block `B_x` (excluding `v₀` in the odd 2-regular case), pair elements arbitrarily
   into a matching `M_B` of size `≤ 2` per block. Since `M₁ ∪ M_B` is a union of two matchings, it
   is bipartite and admits a proper `2`-coloring `f : V → Bool`. In the odd 2-regular case, `v₀`
   is isolated in `M₁ ∪ M_B`, so we recolor `f v₀ := !f u₁` for a neighbor `u₁` of `v₀` in `G`.
3. Then every block has at most `2` vertices of each `f`-color, and every vertex has at most `1`
   `G`-neighbor of its own `f`-color. Thus on each color class `V_c = {v | f v = c}`, both the
   induced graph `G[V_c]` and the intra-block relation `M_c` are matchings; `2`-coloring their
   union on `V_false` with `{0, 1}` and on `V_true` with `{2, 3}` yields a strong `4`-coloring.
-/

namespace OMA.Proof_opg_strong_colorability_R1_H1_R1_H1

open SimpleGraph OMA.S_opg_strong_colorability

/-- A simple graph is a matching if every vertex has at most one neighbor. -/
private def IsMatching {W : Type*} (M : SimpleGraph W) : Prop :=
  ∀ u v w : W, M.Adj u v → M.Adj u w → v = w

/-- Alternating walk along two involutions `p₁, p₂` never collides at an odd distance. -/
private lemma altWalk_ne_odd {W : Type*} (p₁ p₂ : W → W)
    (h1_inv : ∀ x, p₁ (p₁ x) = x) (h2_inv : ∀ x, p₂ (p₂ x) = x)
    (h1_ne : ∀ x, p₁ x ≠ x) (h2_ne : ∀ x, p₂ x ≠ x)
    (v₀ : W) :
    let b : ℕ → W := Nat.rec v₀ (fun k x => if Even k then p₁ x else p₂ x)
    ∀ t i : ℕ, b i ≠ b (i + 2 * t + 1) := by
  intro b t
  have hb_even : ∀ k, Even k → b (k + 1) = p₁ (b k) := fun k hk => by
    change (if Even k then p₁ (b k) else p₂ (b k)) = p₁ (b k)
    rw [if_pos hk]
  have hb_odd : ∀ k, ¬ Even k → b (k + 1) = p₂ (b k) := fun k hk => by
    change (if Even k then p₁ (b k) else p₂ (b k)) = p₂ (b k)
    rw [if_neg hk]
  induction t with
  | zero =>
    intro i hEq
    by_cases hi : Even i
    · rw [show i + 2 * 0 + 1 = i + 1 by omega, hb_even i hi] at hEq
      exact h1_ne (b i) hEq.symm
    · rw [show i + 2 * 0 + 1 = i + 1 by omega, hb_odd i hi] at hEq
      exact h2_ne (b i) hEq.symm
  | succ t ih =>
    intro i hEq
    have hidx : i + 2 * (t + 1) + 1 = (i + 2 * t + 2) + 1 := by omega
    by_cases hi : Even i
    · have hi2 : Even (i + 2 * t + 2) := by
        rcases hi with ⟨m, rfl⟩
        exact ⟨m + t + 1, by omega⟩
      have h1 : b (i + 1) = p₁ (b i) := hb_even i hi
      have h2 : b (i + 2 * (t + 1) + 1) = p₁ (b (i + 2 * t + 2)) := by
        rw [hidx, hb_even _ hi2]
      have hstep : b (i + 1) = b (i + 2 * t + 2) := by
        rw [h1, hEq, h2, h1_inv]
      exact ih (i + 1) (by simpa [show i + 1 + 2 * t + 1 = i + 2 * t + 2 by omega] using hstep)
    · have hi2 : ¬ Even (i + 2 * t + 2) := by
        intro he
        apply hi
        rcases he with ⟨m, hm⟩
        exact ⟨m - t - 1, by omega⟩
      have h1 : b (i + 1) = p₂ (b i) := hb_odd i hi
      have h2 : b (i + 2 * (t + 1) + 1) = p₂ (b (i + 2 * t + 2)) := by
        rw [hidx, hb_odd _ hi2]
      have hstep : b (i + 1) = b (i + 2 * t + 2) := by
        rw [h1, hEq, h2, h2_inv]
      exact ih (i + 1) (by simpa [show i + 1 + 2 * t + 1 = i + 2 * t + 2 by omega] using hstep)

/-- The union of two matchings on a finite vertex set `S` is `2`-colorable. -/
private lemma union_matchings_two_colorable_on {W : Type} [DecidableEq W]
    (M₁ M₂ : SimpleGraph W) (hM₁ : IsMatching M₁) (hM₂ : IsMatching M₂) :
    ∀ n : ℕ, ∀ S : Finset W, S.card = n →
      ∃ f : W → Bool,
        (∀ u ∈ S, ∀ v ∈ S, M₁.Adj u v → f u ≠ f v) ∧
        (∀ u ∈ S, ∀ v ∈ S, M₂.Adj u v → f u ≠ f v) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hcard
    by_cases hS : S = ∅
    · subst hS
      exact ⟨fun _ => false, by simp, by simp⟩
    -- Check if some vertex in S has at most 1 neighbor in S under M₁ ∨ M₂
    by_cases hlow : ∃ v₀ ∈ S, (S.filter fun u => M₁.Adj v₀ u ∨ M₂.Adj v₀ u).card ≤ 1
    · obtain ⟨v₀, hv₀, hdeg1⟩ := hlow
      have her_lt : (S.erase v₀).card < n := by
        rw [Finset.card_erase_of_mem hv₀, hcard]
        have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
        omega
      obtain ⟨f, hf₁, hf₂⟩ := ih (S.erase v₀).card her_lt (S.erase v₀) rfl
      let N : Finset W := S.filter (fun u => M₁.Adj v₀ u ∨ M₂.Adj v₀ u)
      have huniq : ∀ u ∈ N, ∀ w ∈ N, u = w := fun u hu w hw =>
        Finset.card_le_one.mp hdeg1 u hu w hw
      by_cases hN : N.Nonempty
      · obtain ⟨w, hwN⟩ := hN
        let f' : W → Bool := fun u => if u = v₀ then !f w else f u
        have hw_ne : w ≠ v₀ := by
          rcases (Finset.mem_filter.mp hwN).2 with h1 | h2
          · exact h1.ne.symm
          · exact h2.ne.symm
        refine ⟨f', ?_, ?_⟩
        · intro u hu v hv huv
          by_cases hu0 : u = v₀
          · subst hu0
            have hvN : v ∈ N := Finset.mem_filter.mpr ⟨hv, Or.inl huv⟩
            have hvw : v = w := huniq v hvN w hwN
            subst hvw
            simp [f', hw_ne]
          · by_cases hv0 : v = v₀
            · subst hv0
              have huN : u ∈ N := Finset.mem_filter.mpr ⟨hu, Or.inl huv.symm⟩
              have huw : u = w := huniq u huN w hwN
              subst huw
              simp [f', hw_ne]
            · simp only [f', if_neg hu0, if_neg hv0]
              exact hf₁ u (Finset.mem_erase.mpr ⟨hu0, hu⟩) v (Finset.mem_erase.mpr ⟨hv0, hv⟩) huv
        · intro u hu v hv huv
          by_cases hu0 : u = v₀
          · subst hu0
            have hvN : v ∈ N := Finset.mem_filter.mpr ⟨hv, Or.inr huv⟩
            have hvw : v = w := huniq v hvN w hwN
            subst hvw
            simp [f', hw_ne]
          · by_cases hv0 : v = v₀
            · subst hv0
              have huN : u ∈ N := Finset.mem_filter.mpr ⟨hu, Or.inr huv.symm⟩
              have huw : u = w := huniq u huN w hwN
              subst huw
              simp [f', hw_ne]
            · simp only [f', if_neg hu0, if_neg hv0]
              exact hf₂ u (Finset.mem_erase.mpr ⟨hu0, hu⟩) v (Finset.mem_erase.mpr ⟨hv0, hv⟩) huv
      · rw [Finset.not_nonempty_iff_eq_empty] at hN
        refine ⟨f, ?_, ?_⟩
        · intro u hu v hv huv
          have hu0 : u ≠ v₀ := by
            rintro rfl
            have hvN : v ∈ N := Finset.mem_filter.mpr ⟨hv, Or.inl huv⟩
            rw [hN] at hvN; exact Finset.notMem_empty v hvN
          have hv0 : v ≠ v₀ := by
            rintro rfl
            have huN : u ∈ N := Finset.mem_filter.mpr ⟨hu, Or.inl huv.symm⟩
            rw [hN] at huN; exact Finset.notMem_empty u huN
          exact hf₁ u (Finset.mem_erase.mpr ⟨hu0, hu⟩) v (Finset.mem_erase.mpr ⟨hv0, hv⟩) huv
        · intro u hu v hv huv
          have hu0 : u ≠ v₀ := by
            rintro rfl
            have hvN : v ∈ N := Finset.mem_filter.mpr ⟨hv, Or.inr huv⟩
            rw [hN] at hvN; exact Finset.notMem_empty v hvN
          have hv0 : v ≠ v₀ := by
            rintro rfl
            have huN : u ∈ N := Finset.mem_filter.mpr ⟨hu, Or.inr huv.symm⟩
            rw [hN] at huN; exact Finset.notMem_empty u huN
          exact hf₂ u (Finset.mem_erase.mpr ⟨hu0, hu⟩) v (Finset.mem_erase.mpr ⟨hv0, hv⟩) huv
    · -- Every vertex in S has ≥ 2 neighbors in S under M₁ ∨ M₂, hence exact M₁- and M₂-partners in S
      push Not at hlow
      have hpartners : ∀ v ∈ S, (∃ u₁ ∈ S, M₁.Adj v u₁) ∧ (∃ u₂ ∈ S, M₂.Adj v u₂) := by
        intro v hv
        have hgt1 : 1 < (S.filter fun u => M₁.Adj v u ∨ M₂.Adj v u).card := hlow v hv
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt1
        obtain ⟨haS, ha_adj⟩ := Finset.mem_filter.mp ha
        obtain ⟨hbS, hb_adj⟩ := Finset.mem_filter.mp hb
        rcases ha_adj with ha1 | ha2 <;> rcases hb_adj with hb1 | hb2
        · exact False.elim (hab (hM₁ v a b ha1 hb1))
        · exact ⟨⟨a, haS, ha1⟩, ⟨b, hbS, hb2⟩⟩
        · exact ⟨⟨b, hbS, hb1⟩, ⟨a, haS, ha2⟩⟩
        · exact False.elim (hab (hM₂ v a b ha2 hb2))
      -- Define involutions p₁, p₂ on W (equal to M₁/M₂ partner on S, fixed outside S)
      let p₁ : W → W := fun v =>
        if hv : v ∈ S then Classical.choose (hpartners v hv).1 else v
      let p₂ : W → W := fun v =>
        if hv : v ∈ S then Classical.choose (hpartners v hv).2 else v
      have hp₁_mem : ∀ v ∈ S, p₁ v ∈ S := fun v hv => by
        dsimp only [p₁]; rw [dif_pos hv]; exact (Classical.choose_spec (hpartners v hv).1).1
      have hp₁_adj : ∀ v ∈ S, M₁.Adj v (p₁ v) := fun v hv => by
        dsimp only [p₁]; rw [dif_pos hv]; exact (Classical.choose_spec (hpartners v hv).1).2
      have hp₂_mem : ∀ v ∈ S, p₂ v ∈ S := fun v hv => by
        dsimp only [p₂]; rw [dif_pos hv]; exact (Classical.choose_spec (hpartners v hv).2).1
      have hp₂_adj : ∀ v ∈ S, M₂.Adj v (p₂ v) := fun v hv => by
        dsimp only [p₂]; rw [dif_pos hv]; exact (Classical.choose_spec (hpartners v hv).2).2
      have hp₁_eq : ∀ u ∈ S, ∀ v ∈ S, M₁.Adj u v → p₁ u = v := fun u hu v _ huv =>
        hM₁ u (p₁ u) v (hp₁_adj u hu) huv
      have hp₂_eq : ∀ u ∈ S, ∀ v ∈ S, M₂.Adj u v → p₂ u = v := fun u hu v _ huv =>
        hM₂ u (p₂ u) v (hp₂_adj u hu) huv
      have hp₁_inv : ∀ v, p₁ (p₁ v) = v := fun v => by
        by_cases hv : v ∈ S
        · exact hp₁_eq (p₁ v) (hp₁_mem v hv) v hv (hp₁_adj v hv).symm
        · simp [p₁, hv]
      have hp₂_inv : ∀ v, p₂ (p₂ v) = v := fun v => by
        by_cases hv : v ∈ S
        · exact hp₂_eq (p₂ v) (hp₂_mem v hv) v hv (hp₂_adj v hv).symm
        · simp [p₂, hv]
      -- Work inside the subtype S so p₁, p₂ have no fixed points
      let q₁ : S → S := fun x => ⟨p₁ x.1, hp₁_mem x.1 x.2⟩
      let q₂ : S → S := fun x => ⟨p₂ x.1, hp₂_mem x.1 x.2⟩
      have hq₁_inv : ∀ x : S, q₁ (q₁ x) = x := fun x => Subtype.ext (hp₁_inv x.1)
      have hq₂_inv : ∀ x : S, q₂ (q₂ x) = x := fun x => Subtype.ext (hp₂_inv x.1)
      have hq₁_ne : ∀ x : S, q₁ x ≠ x := fun x h =>
        (hp₁_adj x.1 x.2).ne.symm (congrArg Subtype.val h)
      have hq₂_ne : ∀ x : S, q₂ x ≠ x := fun x h =>
        (hp₂_adj x.1 x.2).ne.symm (congrArg Subtype.val h)
      obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      let x₀ : S := ⟨v₀, hv₀⟩
      let b : ℕ → S := Nat.rec x₀ (fun k x => if Even k then q₁ x else q₂ x)
      have hb_even : ∀ k, Even k → b (k + 1) = q₁ (b k) := fun k hk => by
        change (if Even k then q₁ (b k) else q₂ (b k)) = q₁ (b k)
        rw [if_pos hk]
      have hb_odd : ∀ k, ¬ Even k → b (k + 1) = q₂ (b k) := fun k hk => by
        change (if Even k then q₁ (b k) else q₂ (b k)) = q₂ (b k)
        rw [if_neg hk]
      have hne_odd : ∀ t i : ℕ, b i ≠ b (i + 2 * t + 1) :=
        altWalk_ne_odd q₁ q₂ hq₁_inv hq₂_inv hq₁_ne hq₂_ne x₀
      -- Pigeonhole on even indices gives an even period 2 * L with 1 ≤ L ≤ S.card
      have hex_coll : ∃ i j : Fin (S.card + 1), i ≠ j ∧ b (2 * i.val) = b (2 * j.val) := by
        apply Fintype.exists_ne_map_eq_of_card_lt (f := fun i : Fin (S.card + 1) => b (2 * i.val))
        simp [Fintype.card_coe]
      obtain ⟨i₀, j₀, hij_ne, hbij⟩ := hex_coll
      have hstep2_inj : Function.Injective (fun x : S => q₂ (q₁ x)) := fun x y h => by
        have h1 : q₁ x = q₁ y := by
          have := congrArg q₂ h; simpa [hq₂_inv] using this
        have := congrArg q₁ h1; simpa [hq₁_inv] using this
      have hb_two : ∀ k : ℕ, b (2 * (k + 1)) = q₂ (q₁ (b (2 * k))) := fun k => by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
          hb_odd (2 * k + 1) (by rw [Nat.even_add_one]; simp),
          hb_even (2 * k) (even_two_mul k)]
      have hshift : ∀ a d : ℕ, b (2 * a) = b (2 * (a + d)) → b 0 = b (2 * d) := by
        intro a d
        induction a with
        | zero => intro h; simpa using h
        | succ a ih =>
          intro h
          rw [show a + 1 + d = (a + d) + 1 by omega, hb_two, hb_two] at h
          exact ih (hstep2_inj h)
      have hper : ∃ L : ℕ, 1 ≤ L ∧ b (2 * L) = b 0 := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne) with hlt | hgt
        · refine ⟨j₀.val - i₀.val, by omega, ?_⟩
          have hEq : b (2 * i₀.val) = b (2 * (i₀.val + (j₀.val - i₀.val))) := by
            rw [show i₀.val + (j₀.val - i₀.val) = j₀.val by omega]; exact hbij
          exact (hshift i₀.val (j₀.val - i₀.val) hEq).symm
        · refine ⟨i₀.val - j₀.val, by omega, ?_⟩
          have hEq : b (2 * j₀.val) = b (2 * (j₀.val + (i₀.val - j₀.val))) := by
            rw [show j₀.val + (i₀.val - j₀.val) = i₀.val by omega]; exact hbij.symm
          exact (hshift j₀.val (i₀.val - j₀.val) hEq).symm
      obtain ⟨L, hL1, hperL⟩ := hper
      let Aeven : Finset W := (Finset.range L).image (fun k => (b (2 * k)).1)
      let Aodd : Finset W := (Finset.range L).image (fun k => (b (2 * k + 1)).1)
      let C : Finset W := Aeven ∪ Aodd
      have hC_sub : C ⊆ S := by
        intro u hu
        rcases Finset.mem_union.mp hu with h | h
        · rcases Finset.mem_image.mp h with ⟨k, _, rfl⟩; exact (b (2 * k)).2
        · rcases Finset.mem_image.mp h with ⟨k, _, rfl⟩; exact (b (2 * k + 1)).2
      have hdisj : Disjoint Aeven Aodd := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        rcases Finset.mem_image.mp hu1 with ⟨k₁, _, rfl⟩
        rcases Finset.mem_image.mp hu2 with ⟨k₂, _, hEq⟩
        have hEqS : b (2 * k₁) = b (2 * k₂ + 1) := Subtype.ext hEq.symm
        rcases le_or_gt k₁ k₂ with hle | hgt
        · exact hne_odd (k₂ - k₁) (2 * k₁) (by
            rw [show 2 * k₁ + 2 * (k₂ - k₁) + 1 = 2 * k₂ + 1 by omega]; exact hEqS)
        · exact hne_odd (k₁ - k₂ - 1) (2 * k₂ + 1) (by
            rw [show 2 * k₂ + 1 + 2 * (k₁ - k₂ - 1) + 1 = 2 * k₁ by omega]; exact hEqS.symm)
      have hv₀_C : v₀ ∈ C := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩)
      -- Closedness of C under p₁ and p₂, swapping Aeven ↔ Aodd
      have hp₁_even : ∀ u ∈ Aeven, p₁ u ∈ Aodd := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
        refine Finset.mem_image.mpr ⟨k, hk, ?_⟩
        exact congrArg Subtype.val (hb_even (2 * k) (even_two_mul k))
      have hp₁_odd : ∀ u ∈ Aodd, p₁ u ∈ Aeven := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
        refine Finset.mem_image.mpr ⟨k, hk, ?_⟩
        have h := congrArg q₁ (hb_even (2 * k) (even_two_mul k))
        rw [hq₁_inv] at h
        exact (congrArg Subtype.val h).symm
      have hp₂_odd : ∀ u ∈ Aodd, p₂ u ∈ Aeven := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
        have hkL : k < L := Finset.mem_range.mp hk
        have hstep : p₂ (b (2 * k + 1)).1 = (b (2 * (k + 1))).1 := by
          have h := hb_odd (2 * k + 1) (by rw [Nat.even_add_one]; simp)
          rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega] at h
          exact (congrArg Subtype.val h).symm
        rw [hstep]
        by_cases hk' : k + 1 < L
        · exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr hk', rfl⟩
        · have heqL : k + 1 = L := by omega
          rw [heqL, hperL]
          exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
      have hp₂_even : ∀ u ∈ Aeven, p₂ u ∈ Aodd := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
        have hkL : k < L := Finset.mem_range.mp hk
        by_cases hk0 : k = 0
        · subst hk0
          refine Finset.mem_image.mpr ⟨L - 1, Finset.mem_range.mpr (by omega), ?_⟩
          have h := hb_odd (2 * (L - 1) + 1) (by rw [Nat.even_add_one]; simp)
          rw [show 2 * (L - 1) + 1 + 1 = 2 * L by omega, hperL] at h
          have h2 := congrArg q₂ h
          rw [hq₂_inv] at h2
          exact (congrArg Subtype.val h2).symm
        · refine Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), ?_⟩
          have h := hb_odd (2 * (k - 1) + 1) (by rw [Nat.even_add_one]; simp)
          rw [show 2 * (k - 1) + 1 + 1 = 2 * k by omega] at h
          have h2 := congrArg q₂ h
          rw [hq₂_inv] at h2
          exact (congrArg Subtype.val h2).symm
      -- Induct on S \ C
      have hSC_lt : (S \ C).card < n := by
        rw [← hcard]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.sdiff_subset, fun hEq => ?_⟩
        have hv₀_in : v₀ ∈ S \ C := hEq.symm ▸ hv₀
        exact (Finset.mem_sdiff.mp hv₀_in).2 hv₀_C
      obtain ⟨f_rest, hfr₁, hfr₂⟩ := ih (S \ C).card hSC_lt (S \ C) rfl
      let f : W → Bool := fun u =>
        if u ∈ Aeven then false else if u ∈ Aodd then true else f_rest u
      refine ⟨f, ?_, ?_⟩
      · intro u hu v hv huv
        have hpv : p₁ u = v := hp₁_eq u hu v hv huv
        have hpu : p₁ v = u := hp₁_eq v hv u hu huv.symm
        by_cases huE : u ∈ Aeven
        · have hvO : v ∈ Aodd := hpv ▸ hp₁_even u huE
          have hvNotE : v ∉ Aeven := Finset.disjoint_right.mp hdisj hvO
          simp [f, huE, hvNotE, hvO]
        · by_cases huO : u ∈ Aodd
          · have hvE : v ∈ Aeven := hpv ▸ hp₁_odd u huO
            simp [f, huE, huO, hvE]
          · have hvNotE : v ∉ Aeven := fun h => huO (hpu ▸ hp₁_even v h)
            have hvNotO : v ∉ Aodd := fun h => huE (hpu ▸ hp₁_odd v h)
            have huSC : u ∈ S \ C := Finset.mem_sdiff.mpr ⟨hu, by simp [C, huE, huO]⟩
            have hvSC : v ∈ S \ C := Finset.mem_sdiff.mpr ⟨hv, by simp [C, hvNotE, hvNotO]⟩
            simp only [f, if_neg huE, if_neg huO, if_neg hvNotE, if_neg hvNotO]
            exact hfr₁ u huSC v hvSC huv
      · intro u hu v hv huv
        have hpv : p₂ u = v := hp₂_eq u hu v hv huv
        have hpu : p₂ v = u := hp₂_eq v hv u hu huv.symm
        by_cases huE : u ∈ Aeven
        · have hvO : v ∈ Aodd := hpv ▸ hp₂_even u huE
          have hvNotE : v ∉ Aeven := Finset.disjoint_right.mp hdisj hvO
          simp [f, huE, hvNotE, hvO]
        · by_cases huO : u ∈ Aodd
          · have hvE : v ∈ Aeven := hpv ▸ hp₂_odd u huO
            simp [f, huE, huO, hvE]
          · have hvNotE : v ∉ Aeven := fun h => huO (hpu ▸ hp₂_even v h)
            have hvNotO : v ∉ Aodd := fun h => huE (hpu ▸ hp₂_odd v h)
            have huSC : u ∈ S \ C := Finset.mem_sdiff.mpr ⟨hu, by simp [C, huE, huO]⟩
            have hvSC : v ∈ S \ C := Finset.mem_sdiff.mpr ⟨hv, by simp [C, hvNotE, hvNotO]⟩
            simp only [f, if_neg huE, if_neg huO, if_neg hvNotE, if_neg hvNotO]
            exact hfr₂ u huSC v hvSC huv

private lemma union_matchings_two_colorable {W : Type} [Fintype W] [DecidableEq W]
    (M₁ M₂ : SimpleGraph W) (hM₁ : IsMatching M₁) (hM₂ : IsMatching M₂) :
    ∃ f : W → Bool,
      (∀ u v : W, M₁.Adj u v → f u ≠ f v) ∧
      (∀ u v : W, M₂.Adj u v → f u ≠ f v) := by
  obtain ⟨f, h1, h2⟩ := union_matchings_two_colorable_on M₁ M₂ hM₁ hM₂ (Fintype.card W) Finset.univ rfl
  exact ⟨f, fun u v huv => h1 u (Finset.mem_univ u) v (Finset.mem_univ v) huv,
    fun u v huv => h2 u (Finset.mem_univ u) v (Finset.mem_univ v) huv⟩

/-- Deleting a vertex of degree `≤ 1` from a connected graph preserves connectivity. -/
private lemma connected_erase_deg_le_one {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (e₀ : V) (hdeg : G.degree e₀ ≤ 1) (hcard : 2 ≤ Fintype.card V) :
    (G.induce ({e₀}ᶜ : Set V)).Connected := by
  classical
  have hex : ∃ w : V, w ≠ e₀ := by
    by_contra hall
    push Not at hall
    have hle1 : Fintype.card V ≤ 1 := by
      have hsub : (Finset.univ : Finset V) ⊆ {e₀} := fun x _ => Finset.mem_singleton.mpr (hall x)
      simpa using Finset.card_le_card hsub
    omega
  obtain ⟨w₀, hw₀⟩ := hex
  have : Nonempty ({e₀}ᶜ : Set V) := ⟨⟨w₀, hw₀⟩⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨p⟩ := hconn.preconnected x.1 y.1
  let q := p.toPath
  have hnot_mem : e₀ ∉ q.1.support := by
    intro hmem
    have hq_path : q.1.IsPath := q.2
    -- Split the path at e₀; since e₀ ≠ x.1 and e₀ ≠ y.1, e₀ has two distinct neighbors on q!
    have hne_x : e₀ ≠ x.1 := fun h => x.2 (h.symm)
    have hne_y : e₀ ≠ y.1 := fun h => y.2 (h.symm)
    -- Walk.takeUntil and Walk.dropUntil give two distinct neighbors of e₀!
    let pre := q.1.takeUntil e₀ hmem
    let suf := q.1.dropUntil e₀ hmem
    have hstep : ∀ {u v : V} (r : G.Walk u v), u ≠ v →
        ∃ (b : V) (_ : G.Adj u b) (r' : G.Walk b v),
          r.support = u :: r'.support ∧ b ∈ r'.support := by
      intro u v r hne
      cases r with
      | nil => exact False.elim (hne rfl)
      | @cons _ b _ hub r' =>
        exact ⟨b, hub, r', Walk.support_cons hub r', Walk.start_mem_support r'⟩
    obtain ⟨b, h_eb, suf', hsuf_supp, hb_suf'⟩ := hstep suf hne_y
    obtain ⟨a, h_ea, pre', hpre_supp, ha_pre'⟩ := hstep pre.reverse hne_x
    have hab : a ≠ b := by
      intro hEq
      subst hEq
      have hsupp_eq : q.1.support = pre.support ++ suf.support.tail := by
        have := congrArg Walk.support (Walk.take_spec q.1 hmem)
        rw [Walk.support_append] at this
        exact this.symm
      have ha_pre : a ∈ pre.support := by
        have h1 : a ∈ pre.reverse.support := by rw [hpre_supp]; exact List.mem_cons_of_mem _ ha_pre'
        rwa [Walk.support_reverse, List.mem_reverse] at h1
      have ha_suf_tail : a ∈ suf.support.tail := by
        rw [hsuf_supp, List.tail_cons]
        exact hb_suf'
      have hnd : (pre.support ++ suf.support.tail).Nodup := hsupp_eq ▸ hq_path.support_nodup
      exact List.disjoint_of_nodup_append hnd ha_pre ha_suf_tail
    have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset e₀ := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (G.mem_neighborFinset e₀ _).mpr h_ea
      · exact (G.mem_neighborFinset e₀ _).mpr h_eb
    have h2le : 2 ≤ G.degree e₀ := by
      rw [SimpleGraph.degree]
      calc 2 = ({a, b} : Finset V).card := (Finset.card_pair hab).symm
        _ ≤ (G.neighborFinset e₀).card := Finset.card_le_card hsub
    omega
  -- Lift q.1 into G.induce ({e₀}ᶜ)
  have hlift : ∀ {u v : V} (w : G.Walk u v), e₀ ∉ w.support →
      ∀ (hu : u ∈ ({e₀}ᶜ : Set V)) (hv : v ∈ ({e₀}ᶜ : Set V)),
        (G.induce ({e₀}ᶜ : Set V)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro u v w
    induction w with
    | nil =>
      intro _ hu hv
      exact Reachable.refl _
    | @cons u c v huc w' ih =>
      intro hnm hu hv
      have hc : c ∈ ({e₀}ᶜ : Set V) := fun h =>
        hnm (by rw [Walk.support_cons]; exact List.mem_cons_of_mem u (Set.mem_singleton_iff.mp h ▸ Walk.start_mem_support w'))
      have hnm' : e₀ ∉ w'.support := fun h => hnm (by simp [h])
      exact (Adj.reachable (show (G.induce ({e₀}ᶜ : Set V)).Adj ⟨u, hu⟩ ⟨c, hc⟩ from huc)).trans
        (ih hnm' hc hv)
  exact hlift q.1 hnot_mem x.2 y.2

private lemma card_compl_singleton {V : Type*} [Fintype V] [DecidableEq V] (v₀ : V) :
    Fintype.card ({v₀}ᶜ : Set V) = Fintype.card V - 1 := by
  classical
  have hset : (Finset.univ.filter fun x : V => x ∈ ({v₀}ᶜ : Set V)) = Finset.univ.erase v₀ := by
    ext x
    simp [Set.mem_compl_iff, Set.mem_singleton_iff]
  rw [Fintype.card_subtype, hset, Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ]

/-- Matching covering `V` (if `|V|` even) or `V \ {e₀}` with `e₀` isolated (if `|V|` odd) in a
connected graph with `Δ ≤ 2` and `G.degree e₀ ≤ 1`. -/
private lemma exists_matching_of_deg_le_one :
    ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → G.Connected → (∀ v, G.degree v ≤ 2) →
      ∀ e₀ : V, G.degree e₀ ≤ 1 →
        ∃ M : SimpleGraph V, (∀ u v, M.Adj u v → G.Adj u v) ∧ IsMatching M ∧
          (Even n → ∀ v : V, ∃ w : V, M.Adj v w) ∧
          (¬ Even n → (∀ v : V, v ≠ e₀ → ∃ w : V, M.Adj v w) ∧ (∀ w : V, ¬ M.Adj e₀ w)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ G _ hcard hconn hdeg2 e₀ hdeg0
    classical
    rcases (show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega) with rfl | rfl | hn2
    · exact False.elim (by have := Fintype.card_pos_iff.mpr ⟨e₀⟩; omega)
    · refine ⟨⊥, by simp, fun _ _ _ h => h.elim, ?_, ?_⟩
      · intro hev; exact False.elim (absurd hev (by decide))
      · intro _
        refine ⟨fun v hv => ?_, by simp⟩
        have huniq : v = e₀ := Fintype.card_le_one_iff.mp (by omega) v e₀
        exact False.elim (hv huniq)
    · have hex_u₁ : ∃ u₁ : V, G.Adj e₀ u₁ := by
        have hother : ∃ w : V, w ≠ e₀ := by
          by_contra hall; push Not at hall
          have : Fintype.card V ≤ 1 := by
            simpa using Finset.card_le_card (show (Finset.univ : Finset V) ⊆ {e₀} from
              fun x _ => Finset.mem_singleton.mpr (hall x))
          omega
        obtain ⟨w, hw⟩ := hother
        obtain ⟨p⟩ := hconn.preconnected e₀ w
        cases p with
        | nil => exact False.elim (hw rfl)
        | @cons _ u₁ _ h _ => exact ⟨u₁, h⟩
      obtain ⟨u₁, he₀u₁⟩ := hex_u₁
      have hu₁_ne : u₁ ≠ e₀ := he₀u₁.ne.symm
      let V' := ({e₀}ᶜ : Set V)
      let G' : SimpleGraph V' := G.induce V'
      have hcard' : Fintype.card V' = n - 1 := by
        have h1 : Fintype.card V' = Fintype.card V - 1 := card_compl_singleton e₀
        omega
      have hconn' : G'.Connected := connected_erase_deg_le_one G hconn e₀ hdeg0 (by omega)
      have hdeg_le : ∀ x : V', G'.degree x ≤ G.degree x.1 := fun x => by
        rw [SimpleGraph.degree, SimpleGraph.degree]
        have hsub : (G'.neighborFinset x).image Subtype.val ⊆ G.neighborFinset x.1 := by
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
          exact (G.mem_neighborFinset x.1 y.1).mpr ((G'.mem_neighborFinset x y).mp hy)
        rw [← Finset.card_image_of_injective _ Subtype.val_injective]
        exact Finset.card_le_card hsub
      have hdeg2' : ∀ x : V', G'.degree x ≤ 2 := fun x => (hdeg_le x).trans (hdeg2 x.1)
      let u₁' : V' := ⟨u₁, hu₁_ne⟩
      have hdeg_u₁' : G'.degree u₁' ≤ 1 := by
        rw [SimpleGraph.degree]
        have hsub : (G'.neighborFinset u₁').image Subtype.val ⊆ (G.neighborFinset u₁).erase e₀ := by
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
          exact Finset.mem_erase.mpr ⟨y.2, (G.mem_neighborFinset u₁ y.1).mpr ((G'.mem_neighborFinset u₁' y).mp hy)⟩
        have he₀_in : e₀ ∈ G.neighborFinset u₁ := (G.mem_neighborFinset u₁ e₀).mpr he₀u₁.symm
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ Subtype.val_injective,
          Finset.card_erase_of_mem he₀_in] at hle
        have h2 := hdeg2 u₁
        rw [SimpleGraph.degree] at h2
        omega
      obtain ⟨M', hM'sub, hM'match, hM'even, hM'odd⟩ :=
        ih (n - 1) (by omega) V' G' hcard' hconn' hdeg2' u₁' hdeg_u₁'
      by_cases hEv : Even n
      · have hOdd' : ¬ Even (n - 1) := by
          rcases hEv with ⟨m, hm⟩
          intro ⟨k, hk⟩; omega
        obtain ⟨hM'cov, hM'iso⟩ := hM'odd hOdd'
        let M : SimpleGraph V :=
          { Adj := fun a b =>
              (a = e₀ ∧ b = u₁) ∨ (a = u₁ ∧ b = e₀) ∨
              ∃ (ha : a ∈ V') (hb : b ∈ V'), M'.Adj ⟨a, ha⟩ ⟨b, hb⟩
            symm := ⟨fun a b h => by
              rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨ha, hb, hab⟩
              · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr (Or.inr ⟨hb, ha, hab.symm⟩)⟩
            loopless := ⟨fun a h => by
              rcases h with ⟨rfl, h⟩ | ⟨h, rfl⟩ | ⟨ha, _, hab⟩
              · exact hu₁_ne h.symm
              · exact hu₁_ne h.symm
              · exact hab.ne rfl⟩ }
        refine ⟨M, ?_, ?_, ?_, fun h => False.elim (h hEv)⟩
        · intro a b hab
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨ha, hb, hab⟩
          · exact he₀u₁
          · exact he₀u₁.symm
          · exact hM'sub ⟨a, ha⟩ ⟨b, hb⟩ hab
        · intro a b c hab hac
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨ha, hb, hab⟩
          · rcases hac with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨ha', _, _⟩
            · rfl
            · exact False.elim (hu₁_ne h.symm)
            · exact False.elim (ha' rfl)
          · rcases hac with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨ha', hc, hac⟩
            · exact False.elim (hu₁_ne h)
            · rfl
            · exact False.elim (hM'iso ⟨c, hc⟩ (by simpa [u₁'] using hac))
          · rcases hac with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hc, hac⟩
            · exact False.elim (ha h)
            · subst h
              exact False.elim (hM'iso ⟨b, hb⟩ (by simpa [u₁'] using hab))
            · exact congrArg Subtype.val (hM'match ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ hab hac)
        · intro _ v
          by_cases hv0 : v = e₀
          · subst hv0; exact ⟨u₁, Or.inl ⟨rfl, rfl⟩⟩
          · by_cases hv1 : v = u₁
            · subst hv1; exact ⟨e₀, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
            · obtain ⟨w, hw⟩ := hM'cov ⟨v, hv0⟩ (fun h => hv1 (congrArg Subtype.val h))
              exact ⟨w.1, Or.inr (Or.inr ⟨hv0, w.2, hw⟩)⟩
      · have hEv' : Even (n - 1) := by
          rcases Nat.even_or_odd n with h | ⟨m, hm⟩
          · exact False.elim (hEv h)
          · exact ⟨m, by omega⟩
        have hM'cov := hM'even hEv'
        let M : SimpleGraph V :=
          { Adj := fun a b => ∃ (ha : a ∈ V') (hb : b ∈ V'), M'.Adj ⟨a, ha⟩ ⟨b, hb⟩
            symm := ⟨fun _ _ ⟨ha, hb, hab⟩ => ⟨hb, ha, hab.symm⟩⟩
            loopless := ⟨fun _ ⟨_, _, hab⟩ => hab.ne rfl⟩ }
        refine ⟨M, ?_, ?_, fun h => False.elim (hEv h), fun _ => ⟨?_, ?_⟩⟩
        · intro a b ⟨ha, hb, hab⟩
          exact hM'sub ⟨a, ha⟩ ⟨b, hb⟩ hab
        · intro a b c ⟨ha, hb, hab⟩ ⟨_, hc, hac⟩
          exact congrArg Subtype.val (hM'match ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ hab hac)
        · intro v hv0
          obtain ⟨w, hw⟩ := hM'cov ⟨v, hv0⟩
          exact ⟨w.1, hv0, w.2, hw⟩
        · intro w ⟨ha, _, _⟩
          exact ha rfl

/-- Deleting any vertex `v₀` from a connected `2`-regular graph yields a connected graph in which
a neighbor `u₁` of `v₀` has degree `1`. -/
private lemma connected_erase_two_regular {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hreg : ∀ v : V, G.degree v = 2) (v₀ : V) :
    ∃ (u₁ : V) (hu₁ : G.Adj v₀ u₁),
      (G.induce ({v₀}ᶜ : Set V)).Connected ∧
      (G.induce ({v₀}ᶜ : Set V)).degree ⟨u₁, hu₁.ne.symm⟩ ≤ 1 := by
  classical
  have hcard2 : (G.neighborFinset v₀).card = 2 := by
    rw [← SimpleGraph.degree]; exact hreg v₀
  obtain ⟨u₁, u₂, hu12, hnb_eq⟩ := Finset.card_eq_two.mp hcard2
  have hu₁ : G.Adj v₀ u₁ := (G.mem_neighborFinset v₀ u₁).mp (hnb_eq ▸ Finset.mem_insert_self u₁ {u₂})
  have hu₂ : G.Adj v₀ u₂ := (G.mem_neighborFinset v₀ u₂).mp (hnb_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂))
  let V' := ({v₀}ᶜ : Set V)
  let G' : SimpleGraph V' := G.induce V'
  let u₁' : V' := ⟨u₁, hu₁.ne.symm⟩
  let u₂' : V' := ⟨u₂, hu₂.ne.symm⟩
  have hdeg_exact : ∀ x : V',
      G'.degree x = if G.Adj v₀ x.1 then 1 else 2 := by
    intro x
    have hnb_img : (G'.neighborFinset x).image Subtype.val = (G.neighborFinset x.1).erase v₀ := by
      ext z
      simp only [Finset.mem_image, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.2, hy⟩
      · rintro ⟨hz0, hxz⟩
        exact ⟨⟨z, hz0⟩, hxz, rfl⟩
    have hcard_eq : G'.degree x = ((G.neighborFinset x.1).erase v₀).card := by
      rw [SimpleGraph.degree, ← Finset.card_image_of_injective _ Subtype.val_injective, hnb_img]
    rw [hcard_eq]
    by_cases hadj : G.Adj v₀ x.1
    · rw [if_pos hadj]
      have hmem : v₀ ∈ G.neighborFinset x.1 := (G.mem_neighborFinset x.1 v₀).mpr hadj.symm
      rw [Finset.card_erase_of_mem hmem]
      have := hreg x.1
      rw [SimpleGraph.degree] at this
      omega
    · rw [if_neg hadj]
      have hnot : v₀ ∉ G.neighborFinset x.1 := fun h => hadj ((G.mem_neighborFinset x.1 v₀).mp h).symm
      rw [Finset.erase_eq_of_notMem hnot]
      exact hreg x.1
  -- Show u₂' is reachable from u₁' in G' by handshaking on u₁''s connected component C
  let C : Finset V' := Finset.univ.filter (fun x => G'.Reachable u₁' x)
  have hu₁'_C : u₁' ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl _⟩
  have hu₂'_C : u₂' ∈ C := by
    by_contra hu₂_not
    let GC : SimpleGraph C := G'.induce (C : Set V')
    have hdeg_C : ∀ x : C, GC.degree x = G'.degree x.1 := by
      intro x
      rw [SimpleGraph.degree, SimpleGraph.degree]
      have himg : (GC.neighborFinset x).image Subtype.val = G'.neighborFinset x.1 := by
        ext y
        simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨z, hz, rfl⟩; exact hz
        · intro hxy
          have hyC : y ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp x.2).2.trans (Adj.reachable hxy)⟩
          exact ⟨⟨y, hyC⟩, hxy, rfl⟩
      rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg]
    have hsum_even : Even (∑ x : C, GC.degree x) := by
      rw [SimpleGraph.sum_degrees_eq_twice_card_edges]
      exact even_two_mul _
    have hsum_val : (∑ x : C, GC.degree x) = ∑ x ∈ C, G'.degree x := by
      rw [← Finset.sum_attach C (fun x => G'.degree x)]
      exact Finset.sum_congr rfl fun x _ => hdeg_C x
    rw [hsum_val] at hsum_even
    have hsum_split : (∑ x ∈ C, G'.degree x) = G'.degree u₁' + ∑ x ∈ C.erase u₁', G'.degree x := by
      rw [← Finset.add_sum_erase C _ hu₁'_C]
    have hdeg_u1 : G'.degree u₁' = 1 := by rw [hdeg_exact u₁', if_pos hu₁]
    have hdeg_rest : ∀ x ∈ C.erase u₁', G'.degree x = 2 := by
      intro x hx
      obtain ⟨hx_ne1, hxC⟩ := Finset.mem_erase.mp hx
      rw [hdeg_exact x, if_neg]
      intro hadj
      have hmem : x.1 ∈ G.neighborFinset v₀ := (G.mem_neighborFinset v₀ x.1).mpr hadj
      rw [hnb_eq] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2
      · exact hx_ne1 (Subtype.ext h1)
      · exact hu₂_not (by convert hxC using 1; exact Subtype.ext h2.symm)
    rw [hsum_split, hdeg_u1, Finset.sum_congr rfl hdeg_rest, Finset.sum_const, smul_eq_mul] at hsum_even
    rcases hsum_even with ⟨k, hk⟩
    omega
  -- Now every w : V' is reachable from u₁' in G'
  have : Nonempty V' := ⟨u₁'⟩
  have hconn' : G'.Connected := by
    refine ⟨fun x y => ?_⟩
    have hto : ∀ w : V', G'.Reachable u₁' w := by
      intro w
      obtain ⟨p⟩ := hconn.preconnected v₀ w.1
      let q := p.toPath
      have hfirst : ∀ {b c : V} (r : G.Walk b c), b ≠ c → r.IsPath →
          ∃ (a : V) (_ : G.Adj b a) (r' : G.Walk a c), b ∉ r'.support := by
        intro b c r hne hpath
        cases r with
        | nil => exact False.elim (hne rfl)
        | @cons _ a _ hba r' =>
          have hnd := hpath.support_nodup
          simp only [Walk.support_cons, List.nodup_cons] at hnd
          exact ⟨a, hba, r', hnd.1⟩
      obtain ⟨a, hv₀a, q', hnot_v₀⟩ := hfirst q.1 (fun h => w.2 h.symm) q.2
      have hlift : ∀ {b c : V} (r : G.Walk b c), v₀ ∉ r.support →
          ∀ (hb : b ∈ V') (hc : c ∈ V'), G'.Reachable ⟨b, hb⟩ ⟨c, hc⟩ := by
        intro b c r
        induction r with
        | nil => intro _ _ _; exact Reachable.refl _
        | @cons b d c hbd r' ih =>
          intro hnm hb hc
          have hd : d ∈ V' := fun h =>
            hnm (by rw [Walk.support_cons]; exact List.mem_cons_of_mem b (Set.mem_singleton_iff.mp h ▸ Walk.start_mem_support r'))
          have hnm' : v₀ ∉ r'.support := fun h => hnm (by simp [h])
          exact (Adj.reachable (show G'.Adj ⟨b, hb⟩ ⟨d, hd⟩ from hbd)).trans (ih hnm' hd hc)
      have haV' : a ∈ V' := hv₀a.ne.symm
      have haw : G'.Reachable ⟨a, haV'⟩ w := hlift q' hnot_v₀ haV' w.2
      have ha_mem : a ∈ G.neighborFinset v₀ := (G.mem_neighborFinset v₀ a).mpr hv₀a
      rw [hnb_eq] at ha_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
      rcases ha_mem with rfl | rfl
      · exact haw
      · exact (Finset.mem_filter.mp hu₂'_C).2.trans haw
    exact (hto x).symm.trans (hto y)
  exact ⟨u₁, hu₁, hconn', by rw [hdeg_exact u₁', if_pos hu₁]⟩

/-- Pairing adjacent elements `(0, 1)` and `(2, 3)` of a nodup list gives a matching. -/
private def listPairAdj {V : Type*} (L : List V) (u v : V) : Prop :=
  (∃ h : 1 < L.length, (u = L[0]'(by omega) ∧ v = L[1]'h) ∨ (u = L[1]'h ∧ v = L[0]'(by omega))) ∨
  (∃ h : 3 < L.length, (u = L[2]'(by omega) ∧ v = L[3]'h) ∨ (u = L[3]'h ∧ v = L[2]'(by omega)))

private lemma listPairAdj_symm {V : Type*} {L : List V} {u v : V} (h : listPairAdj L u v) :
    listPairAdj L v u := by
  rcases h with ⟨h1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨h3, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact Or.inl ⟨h1, Or.inr ⟨rfl, rfl⟩⟩
  · exact Or.inl ⟨h1, Or.inl ⟨rfl, rfl⟩⟩
  · exact Or.inr ⟨h3, Or.inr ⟨rfl, rfl⟩⟩
  · exact Or.inr ⟨h3, Or.inl ⟨rfl, rfl⟩⟩

private lemma listPairAdj_irrefl {V : Type*} {L : List V} (hnd : L.Nodup) {u : V} :
    ¬ listPairAdj L u u := by
  rintro (⟨h1, ⟨h_a, h_b⟩ | ⟨h_a, h_b⟩⟩ | ⟨h3, ⟨h_a, h_b⟩ | ⟨h_a, h_b⟩⟩)
  · have := (List.Nodup.getElem_inj_iff hnd).mp (h_a.symm.trans h_b); omega
  · have := (List.Nodup.getElem_inj_iff hnd).mp (h_a.symm.trans h_b); omega
  · have := (List.Nodup.getElem_inj_iff hnd).mp (h_a.symm.trans h_b); omega
  · have := (List.Nodup.getElem_inj_iff hnd).mp (h_a.symm.trans h_b); omega

private lemma listPairAdj_matching {V : Type*} {L : List V} (hnd : L.Nodup) {u v w : V}
    (huv : listPairAdj L u v) (huw : listPairAdj L u w) : v = w := by
  rcases huv with ⟨h1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨h3, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    rcases huw with ⟨h1', ⟨h_eq, rfl⟩ | ⟨h_eq, rfl⟩⟩ | ⟨h3', ⟨h_eq, rfl⟩ | ⟨h_eq, rfl⟩⟩
  all_goals first | rfl | (have := (List.Nodup.getElem_inj_iff hnd).mp h_eq; omega)

private lemma listPairAdj_mem {V : Type*} {L : List V} {u v : V} (h : listPairAdj L u v) :
    u ∈ L ∧ v ∈ L := by
  rcases h with ⟨h1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨h3, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    exact ⟨List.getElem_mem _, List.getElem_mem _⟩

/-- For a nodup list `L` of length `≤ 4`, any `f : V → Bool` proper on `listPairAdj L` assigns each
color `c` to at most `2` elements (and at most `1` if `L.length = 2`). -/
private lemma list_filter_card_le {V : Type*} [DecidableEq V] (L : List V) (hnd : L.Nodup)
    (hlen : L.length ≤ 4) (f : V → Bool)
    (hprop : ∀ u v, listPairAdj L u v → f u ≠ f v) (c : Bool) :
    (L.toFinset.filter fun v => f v = c).card ≤ (L.length + 1) / 2 := by
  match L with
  | [] => simp
  | [a] =>
    have hle : (([a] : List V).toFinset.filter fun v => f v = c).card ≤ ([a] : List V).toFinset.card :=
      Finset.card_filter_le _ _
    simp at hle ⊢; omega
  | [a, b] =>
    have hab : listPairAdj [a, b] a b := Or.inl ⟨by simp, Or.inl ⟨rfl, rfl⟩⟩
    have hne : f a ≠ f b := hprop a b hab
    have hfa_or : f a ≠ c ∨ f b ≠ c := by
      by_cases h1 : f a = c
      · right; intro h2; exact hne (h1.trans h2.symm)
      · exact Or.inl h1
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, List.length_cons,
      List.length_nil]
    rcases hfa_or with h1 | h2
    · rw [Finset.filter_insert, if_neg h1]
      exact (Finset.card_filter_le _ _).trans (by simp)
    · rw [Finset.filter_insert, Finset.filter_singleton, if_neg h2]
      split_ifs <;> simp
  | [a, b, d] =>
    have hab : listPairAdj [a, b, d] a b := Or.inl ⟨by simp, Or.inl ⟨rfl, rfl⟩⟩
    have hne : f a ≠ f b := hprop a b hab
    have hfa_or : f a ≠ c ∨ f b ≠ c := by
      by_cases h1 : f a = c
      · right; intro h2; exact hne (h1.trans h2.symm)
      · exact Or.inl h1
    have hsub : ([a, b, d] : List V).toFinset = {a, b, d} := by simp
    rw [hsub]
    simp only [List.length_cons, List.length_nil]
    have hcard_le : (({a, b, d} : Finset V).filter fun v => f v = c).card ≤ 2 := by
      rcases hfa_or with h1 | h2
      · rw [Finset.filter_insert, if_neg h1]
        exact (Finset.card_filter_le _ _).trans (by exact Finset.card_le_two)
      · rw [Finset.filter_insert, Finset.filter_insert, if_neg h2]
        split_ifs
        · calc (insert a (Finset.filter (fun v => f v = c) {d})).card
              ≤ (Finset.filter (fun v => f v = c) {d}).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({d} : Finset V).card + 1 := Nat.add_le_add_right (Finset.card_filter_le _ _) 1
            _ = 2 := by simp
        · exact (Finset.card_filter_le _ _).trans (by simp)
    omega
  | [a, b, d, e] =>
    have hab : listPairAdj [a, b, d, e] a b := Or.inl ⟨by simp, Or.inl ⟨rfl, rfl⟩⟩
    have hde : listPairAdj [a, b, d, e] d e := Or.inr ⟨by simp, Or.inl ⟨rfl, rfl⟩⟩
    have hne1 : f a ≠ f b := hprop a b hab
    have hne2 : f d ≠ f e := hprop d e hde
    have h1 : (({a, b} : Finset V).filter fun v => f v = c).card ≤ 1 := by
      by_cases ha : f a = c
      · have hb : f b ≠ c := fun h => hne1 (ha.trans h.symm)
        rw [Finset.filter_insert, if_pos ha, Finset.filter_singleton, if_neg hb]; simp
      · rw [Finset.filter_insert, if_neg ha]
        exact (Finset.card_filter_le _ _).trans (by simp)
    have h2 : (({d, e} : Finset V).filter fun v => f v = c).card ≤ 1 := by
      by_cases hd : f d = c
      · have he : f e ≠ c := fun h => hne2 (hd.trans h.symm)
        rw [Finset.filter_insert, if_pos hd, Finset.filter_singleton, if_neg he]; simp
      · rw [Finset.filter_insert, if_neg hd]
        exact (Finset.card_filter_le _ _).trans (by simp)
    have hunion : ([a, b, d, e] : List V).toFinset = ({a, b} : Finset V) ∪ {d, e} := by
      ext x; simp; tauto
    rw [hunion, Finset.filter_union]
    have hle := (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)
    simp only [List.length_cons, List.length_nil]
    omega
  | _ :: _ :: _ :: _ :: _ :: _ =>
    simp at hlen; omega

/-- Build an intra-block pairing matching `M_B` on `V` (optionally leaving `v₀` isolated when its
block has size `≤ 3`) such that every `M_B`-proper `2`-coloring has at most `2` vertices of each
color in every block. -/
private lemma exists_block_matching {V : Type} [Fintype V] [DecidableEq V]
    (part : V → V) (hpart : ∀ x, (Finset.univ.filter fun v => part v = x).card ≤ 4)
    (v₀ : Option V)
    (hv₀ : ∀ a, v₀ = some a → (Finset.univ.filter fun v => part v = part a).card ≤ 3) :
    ∃ MB : SimpleGraph V, IsMatching MB ∧
      (∀ a, v₀ = some a → ∀ u, ¬ MB.Adj a u) ∧
      ∀ (f : V → Bool), (∀ u v, MB.Adj u v → f u ≠ f v) →
        ∀ (x : V) (c : Bool),
          ((Finset.univ.filter fun v => part v = x).filter fun v => f v = c).card ≤ 2 := by
  classical
  let B : V → Finset V := fun x => Finset.univ.filter (fun v => part v = x)
  let B' : V → Finset V := fun x => v₀.elim (B x) (fun a => (B x).erase a)
  let L : V → List V := fun x => (B' x).toList
  have hL_nd : ∀ x, (L x).Nodup := fun x => Finset.nodup_toList (B' x)
  have hL_toFinset : ∀ x, (L x).toFinset = B' x := fun x => Finset.toList_toFinset (B' x)
  let MB : SimpleGraph V :=
    { Adj := fun u v => part u = part v ∧ listPairAdj (L (part u)) u v
      symm := ⟨fun u v ⟨hp, hadj⟩ => ⟨hp.symm, hp ▸ listPairAdj_symm hadj⟩⟩
      loopless := ⟨fun u ⟨_, hadj⟩ => listPairAdj_irrefl (hL_nd (part u)) hadj⟩ }
  refine ⟨MB, ?_, ?_, ?_⟩
  · intro u v w ⟨hp1, hadj1⟩ ⟨_, hadj2⟩
    exact listPairAdj_matching (hL_nd (part u)) hadj1 hadj2
  · intro a ha u ⟨_, hadj⟩
    have hmem : a ∈ L (part a) := (listPairAdj_mem hadj).1
    have hmem' : a ∈ B' (part a) := by rwa [← hL_toFinset, List.mem_toFinset]
    dsimp only [B'] at hmem'
    rw [ha] at hmem'
    exact (Finset.notMem_erase a (B (part a))) hmem'
  · intro f hprop x c
    change ((B x).filter fun v => f v = c).card ≤ 2
    have hpropL : ∀ u v, listPairAdj (L x) u v → f u ≠ f v := by
      intro u v hadj
      have ⟨huL, hvL⟩ := listPairAdj_mem hadj
      have huB' : u ∈ B' x := by rwa [← hL_toFinset, List.mem_toFinset]
      have hvB' : v ∈ B' x := by rwa [← hL_toFinset, List.mem_toFinset]
      have hB'_sub : B' x ⊆ B x := by
        dsimp only [B']
        cases v₀ with
        | none => exact Finset.Subset.refl _
        | some a => exact Finset.erase_subset a (B x)
      have hpu : part u = x := (Finset.mem_filter.mp (hB'_sub huB')).2
      have hpv : part v = x := (Finset.mem_filter.mp (hB'_sub hvB')).2
      exact hprop u v ⟨hpu.trans hpv.symm, hpu.symm ▸ hadj⟩
    cases hv : v₀ with
    | none =>
      have hB'eq : B' x = B x := by dsimp only [B']; rw [hv]; rfl
      have hlen : (L x).length ≤ 4 := by
        dsimp only [L]; rw [Finset.length_toList, hB'eq]; exact hpart x
      have hle := list_filter_card_le (L x) (hL_nd x) hlen f hpropL c
      rw [hL_toFinset, hB'eq] at hle
      omega
    | some a =>
      have hB'eq : B' x = (B x).erase a := by dsimp only [B']; rw [hv]; rfl
      by_cases hax : a ∈ B x
      · have hpa : part a = x := (Finset.mem_filter.mp hax).2
        have hB3 : (B x).card ≤ 3 := hpa ▸ hv₀ a hv
        have hlen : (L x).length ≤ 2 := by
          dsimp only [L]; rw [Finset.length_toList, hB'eq, Finset.card_erase_of_mem hax]; omega
        have hle := list_filter_card_le (L x) (hL_nd x) (by omega) f hpropL c
        rw [hL_toFinset, hB'eq] at hle
        have hB_eq : B x = insert a ((B x).erase a) := (Finset.insert_erase hax).symm
        rw [hB_eq, Finset.filter_insert]
        split_ifs
        · calc (insert a (((B x).erase a).filter fun v => f v = c)).card
              ≤ (((B x).erase a).filter fun v => f v = c).card + 1 := Finset.card_insert_le _ _
            _ ≤ 2 := by omega
        · omega
      · have her : (B x).erase a = B x := Finset.erase_eq_of_notMem hax
        have hB'eq2 : B' x = B x := hB'eq.trans her
        have hlen : (L x).length ≤ 4 := by
          dsimp only [L]; rw [Finset.length_toList, hB'eq2]; exact hpart x
        have hle := list_filter_card_le (L x) (hL_nd x) hlen f hpropL c
        rw [hL_toFinset, hB'eq2] at hle
        omega

/-- From a balanced `2`-coloring `f : V → Bool` where each color class induces a matching in `G`
and intersects every block in at most `2` vertices, construct a strong `4`-coloring of `G`. -/
private lemma strong_four_color_of_balanced_split {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (part : V → V) (f : V → Bool)
    (hG_match : ∀ c : Bool, ∀ u v w : V, f u = c → f v = c → f w = c →
      G.Adj u v → G.Adj u w → v = w)
    (hB_le2 : ∀ (x : V) (c : Bool),
      ((Finset.univ.filter fun v => part v = x).filter fun v => f v = c).card ≤ 2) :
    ∃ col : V → Fin 4,
      (∀ u v : V, G.Adj u v → col u ≠ col v) ∧
      (∀ u v : V, part u = part v → u ≠ v → col u ≠ col v) := by
  classical
  have hcolor_half : ∀ c : Bool,
      ∃ g : {v : V // f v = c} → Bool,
        (∀ u v : {v : V // f v = c}, G.Adj u.1 v.1 → g u ≠ g v) ∧
        (∀ u v : {v : V // f v = c}, part u.1 = part v.1 → u ≠ v → g u ≠ g v) := by
    intro c
    let W := {v : V // f v = c}
    let M₁ : SimpleGraph W :=
      { Adj := fun u v => G.Adj u.1 v.1
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun _ h => h.ne rfl⟩ }
    let M₂ : SimpleGraph W :=
      { Adj := fun u v => part u.1 = part v.1 ∧ u ≠ v
        symm := ⟨fun _ _ ⟨hp, hne⟩ => ⟨hp.symm, hne.symm⟩⟩
        loopless := ⟨fun _ ⟨_, hne⟩ => hne rfl⟩ }
    have hM₁ : IsMatching M₁ := fun u v w huv huw =>
      Subtype.ext (hG_match c u.1 v.1 w.1 u.2 v.2 w.2 huv huw)
    have hM₂ : IsMatching M₂ := by
      intro u v w ⟨hp1, hne1⟩ ⟨hp2, hne2⟩
      by_contra hvw
      have hsub : ({u.1, v.1, w.1} : Finset V) ⊆
          (Finset.univ.filter fun z => part z = part u.1).filter fun z => f z = c := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, u.2⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1.symm⟩, v.2⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2.symm⟩, w.2⟩
      have hne_uv : u.1 ≠ v.1 := fun h => hne1 (Subtype.ext h)
      have hne_uw : u.1 ≠ w.1 := fun h => hne2 (Subtype.ext h)
      have hne_vw : v.1 ≠ w.1 := fun h => hvw (Subtype.ext h)
      have hcard3 : ({u.1, v.1, w.1} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hne_vw]
        simp [hne_uv, hne_uw]
      have hle2 := hB_le2 (part u.1) c
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨g, hg1, hg2⟩ := union_matchings_two_colorable M₁ M₂ hM₁ hM₂
    exact ⟨g, hg1, fun u v hp hne => hg2 u v ⟨hp, hne⟩⟩
  obtain ⟨g0, hg0_G, hg0_B⟩ := hcolor_half false
  obtain ⟨g1, hg1_G, hg1_B⟩ := hcolor_half true
  let fin4OfBool : Bool → Bool → Fin 4
    | false, false => 0
    | false, true => 1
    | true, false => 2
    | true, true => 3
  have hfin4_inj : ∀ a₁ a₂ b₁ b₂ : Bool,
      fin4OfBool a₁ a₂ = fin4OfBool b₁ b₂ → a₁ = b₁ ∧ a₂ = b₂ := by
    intro a₁ a₂ b₁ b₂
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> decide
  let col : V → Fin 4 := fun v =>
    if hf : f v = false then fin4OfBool false (g0 ⟨v, hf⟩)
    else fin4OfBool true (g1 ⟨v, Bool.eq_true_of_not_eq_false hf⟩)
  refine ⟨col, ?_, ?_⟩
  · intro u v huv
    dsimp only [col]
    by_cases hu : f u = false <;> by_cases hv : f v = false
    · rw [dif_pos hu, dif_pos hv]
      exact fun h => hg0_G ⟨u, hu⟩ ⟨v, hv⟩ huv (hfin4_inj _ _ _ _ h).2
    · rw [dif_pos hu, dif_neg hv]
      exact fun h => Bool.false_ne_true (hfin4_inj _ _ _ _ h).1
    · rw [dif_neg hu, dif_pos hv]
      exact fun h => Bool.false_ne_true (hfin4_inj _ _ _ _ h).1.symm
    · rw [dif_neg hu, dif_neg hv]
      exact fun h => hg1_G ⟨u, Bool.eq_true_of_not_eq_false hu⟩
        ⟨v, Bool.eq_true_of_not_eq_false hv⟩ huv (hfin4_inj _ _ _ _ h).2
  · intro u v hp hne_uv
    dsimp only [col]
    by_cases hu : f u = false <;> by_cases hv : f v = false
    · rw [dif_pos hu, dif_pos hv]
      exact fun h => hg0_B ⟨u, hu⟩ ⟨v, hv⟩ hp
        (fun hEq => hne_uv (congrArg Subtype.val hEq)) (hfin4_inj _ _ _ _ h).2
    · rw [dif_pos hu, dif_neg hv]
      exact fun h => Bool.false_ne_true (hfin4_inj _ _ _ _ h).1
    · rw [dif_neg hu, dif_pos hv]
      exact fun h => Bool.false_ne_true (hfin4_inj _ _ _ _ h).1.symm
    · rw [dif_neg hu, dif_neg hv]
      exact fun h => hg1_B ⟨u, Bool.eq_true_of_not_eq_false hu⟩
        ⟨v, Bool.eq_true_of_not_eq_false hv⟩ hp
        (fun hEq => hne_uv (congrArg Subtype.val hEq)) (hfin4_inj _ _ _ _ h).2

end OMA.Proof_opg_strong_colorability_R1_H1_R1_H1

open SimpleGraph OMA.S_opg_strong_colorability OMA.Proof_opg_strong_colorability_R1_H1_R1_H1

theorem OMA.solution : OMA.R_opg_strong_colorability_R1_H1_R1.H1 := by
  classical
  intro V _ _ G _ hmax hcard hconn _ part hpart
  rw [hmax] at hcard hpart ⊢
  have hdeg2 : ∀ v : V, G.degree v ≤ 2 := fun v => hmax ▸ G.degree_le_maxDegree v
  -- Helper: if every vertex of degree 2 has a G-neighbor of opposite f-color, each color class is a matching
  have hmatch_of_opp : ∀ (f : V → Bool),
      (∀ v : V, G.degree v = 2 → ∃ w : V, G.Adj v w ∧ f v ≠ f w) →
      ∀ c : Bool, ∀ u v w : V, f u = c → f v = c → f w = c →
        G.Adj u v → G.Adj u w → v = w := by
    intro f hopp c u v w hu hv hw huv huw
    by_contra hvw
    have hsub2 : ({v, w} : Finset V) ⊆ G.neighborFinset u := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact (G.mem_neighborFinset u _).mpr huv
      · exact (G.mem_neighborFinset u _).mpr huw
    have hge2 : 2 ≤ G.degree u := by
      rw [SimpleGraph.degree]
      calc 2 = ({v, w} : Finset V).card := (Finset.card_pair hvw).symm
        _ ≤ (G.neighborFinset u).card := Finset.card_le_card hsub2
    have hdeg_eq2 : G.degree u = 2 := le_antisymm (hdeg2 u) hge2
    obtain ⟨z, huz, hne_uz⟩ := hopp u hdeg_eq2
    have hz_ne_v : z ≠ v := fun h => hne_uz (by rw [hu, h, hv])
    have hz_ne_w : z ≠ w := fun h => hne_uz (by rw [hu, h, hw])
    have hsub3 : ({z, v, w} : Finset V) ⊆ G.neighborFinset u := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact (G.mem_neighborFinset u _).mpr huz
      · exact (G.mem_neighborFinset u _).mpr huv
      · exact (G.mem_neighborFinset u _).mpr huw
    have hcard3 : ({z, v, w} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hvw]
      simp [hz_ne_v, hz_ne_w]
    have hle := Finset.card_le_card hsub3
    rw [hcard3, ← SimpleGraph.degree, hdeg_eq2] at hle
    omega
  -- Split into Path case (∃ e₀, deg e₀ ≤ 1) vs 2-Regular Cycle case (∀ v, deg v = 2)
  by_cases hpath : ∃ e₀ : V, G.degree e₀ ≤ 1
  · obtain ⟨e₀, he₀⟩ := hpath
    obtain ⟨M₁, hM₁sub, hM₁match, hM₁even, hM₁odd⟩ :=
      exists_matching_of_deg_le_one (Fintype.card V) V G rfl hconn hdeg2 e₀ he₀
    obtain ⟨MB, hMBmatch, _, hMBbal⟩ := exists_block_matching part hpart none (by simp)
    obtain ⟨f, hf1, hfB⟩ := union_matchings_two_colorable M₁ MB hM₁match hMBmatch
    have hopp : ∀ v : V, G.degree v = 2 → ∃ w : V, G.Adj v w ∧ f v ≠ f w := by
      intro v hv2
      have hcov : ∃ w : V, M₁.Adj v w := by
        by_cases hEv : Even (Fintype.card V)
        · exact hM₁even hEv v
        · have hv_ne : v ≠ e₀ := by rintro rfl; omega
          exact (hM₁odd hEv).1 v hv_ne
      obtain ⟨w, hvw⟩ := hcov
      exact ⟨w, hM₁sub v w hvw, hf1 v w hvw⟩
    exact strong_four_color_of_balanced_split G part f (hmatch_of_opp f hopp) (hMBbal f hfB)
  · push Not at hpath
    have hreg : ∀ v : V, G.degree v = 2 := fun v => le_antisymm (hdeg2 v) (by have := hpath v; omega)
    by_cases hEv : Even (Fintype.card V)
    · -- Even 2-regular graph: pick any v₀, delete v₀, match V' \ {u₁'}, add {v₀, u₁} for perfect matching!
      have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      let v₀ : V := Classical.arbitrary V
      obtain ⟨u₁, hv₀u₁, hconn', hdeg_u₁'⟩ := connected_erase_two_regular G hconn hreg v₀
      let V' := ({v₀}ᶜ : Set V)
      let G' : SimpleGraph V' := G.induce V'
      have hcard' : Fintype.card V' = Fintype.card V - 1 := card_compl_singleton v₀
      have hdeg2' : ∀ x : V', G'.degree x ≤ 2 := fun x => by
        rw [SimpleGraph.degree]
        have hsub : (G'.neighborFinset x).image Subtype.val ⊆ G.neighborFinset x.1 := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
          exact (G.mem_neighborFinset x.1 y.1).mpr ((G'.mem_neighborFinset x y).mp hy)
        rw [← Finset.card_image_of_injective _ Subtype.val_injective]
        exact (Finset.card_le_card hsub).trans (by rw [← SimpleGraph.degree]; exact hdeg2 x.1)
      let u₁' : V' := ⟨u₁, hv₀u₁.ne.symm⟩
      obtain ⟨M', hM'sub, hM'match, _, hM'odd⟩ :=
        exists_matching_of_deg_le_one (Fintype.card V - 1) V' G' hcard' hconn' hdeg2' u₁' hdeg_u₁'
      have hOdd' : ¬ Even (Fintype.card V - 1) := by
        rcases hEv with ⟨m, hm⟩
        intro ⟨k, hk⟩; omega
      obtain ⟨hM'cov, hM'iso⟩ := hM'odd hOdd'
      let M₁ : SimpleGraph V :=
        { Adj := fun a b =>
            (a = v₀ ∧ b = u₁) ∨ (a = u₁ ∧ b = v₀) ∨
            ∃ (ha : a ∈ V') (hb : b ∈ V'), M'.Adj ⟨a, ha⟩ ⟨b, hb⟩
          symm := ⟨fun a b h => by
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨ha, hb, hab⟩
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr (Or.inr ⟨hb, ha, hab.symm⟩)⟩
          loopless := ⟨fun a h => by
            rcases h with ⟨rfl, h⟩ | ⟨h, rfl⟩ | ⟨ha, _, hab⟩
            · exact hv₀u₁.ne h
            · exact hv₀u₁.ne h
            · exact hab.ne rfl⟩ }
      have hM₁sub : ∀ a b, M₁.Adj a b → G.Adj a b := fun a b h => by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨ha, hb, hab⟩
        · exact hv₀u₁
        · exact hv₀u₁.symm
        · exact hM'sub ⟨a, ha⟩ ⟨b, hb⟩ hab
      have hM₁match : IsMatching M₁ := fun a b c hab hac => by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨ha, hb, hab⟩
        · rcases hac with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨ha', _, _⟩
          · rfl
          · exact False.elim (hv₀u₁.ne h)
          · exact False.elim (ha' rfl)
        · rcases hac with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨ha', hc, hac⟩
          · exact False.elim (hv₀u₁.ne h.symm)
          · rfl
          · exact False.elim (hM'iso ⟨c, hc⟩ (by simpa [u₁'] using hac))
        · rcases hac with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hc, hac⟩
          · exact False.elim (ha h)
          · subst h
            exact False.elim (hM'iso ⟨b, hb⟩ (by simpa [u₁'] using hab))
          · exact congrArg Subtype.val (hM'match ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ hab hac)
      obtain ⟨MB, hMBmatch, _, hMBbal⟩ := exists_block_matching part hpart none (by simp)
      obtain ⟨f, hf1, hfB⟩ := union_matchings_two_colorable M₁ MB hM₁match hMBmatch
      have hopp : ∀ v : V, G.degree v = 2 → ∃ w : V, G.Adj v w ∧ f v ≠ f w := by
        intro v _
        have hcov : ∃ w : V, M₁.Adj v w := by
          by_cases hv0 : v = v₀
          · subst hv0; exact ⟨u₁, Or.inl ⟨rfl, rfl⟩⟩
          · by_cases hv1 : v = u₁
            · subst hv1; exact ⟨v₀, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
            · obtain ⟨w, hw⟩ := hM'cov ⟨v, hv0⟩ (fun h => hv1 (congrArg Subtype.val h))
              exact ⟨w.1, Or.inr (Or.inr ⟨hv0, w.2, hw⟩)⟩
        obtain ⟨w, hvw⟩ := hcov
        exact ⟨w, hM₁sub v w hvw, hf1 v w hvw⟩
      exact strong_four_color_of_balanced_split G part f (hmatch_of_opp f hopp) (hMBbal f hfB)
    · -- Odd 2-regular graph: some block has odd size ≤ 3; pick v₀ in that block!
      have hex_odd_block : ∃ x : V, ¬ Even (Finset.univ.filter fun v => part v = x).card := by
        by_contra hall
        push Not at hall
        have hsum_even : Even (∑ x : V, (Finset.univ.filter fun v => part v = x).card) :=
          Finset.even_sum _ (fun x _ => hall x)
        have hsum_eq : (∑ x : V, (Finset.univ.filter fun v => part v = x).card) = Fintype.card V := by
          simpa using (Finset.card_eq_sum_card_fiberwise (f := part) (s := Finset.univ)
            (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
        rw [hsum_eq] at hsum_even
        exact hEv hsum_even
      obtain ⟨x₀, hx₀_odd⟩ := hex_odd_block
      have hpos₀ : 0 < (Finset.univ.filter fun v => part v = x₀).card := by
        by_contra h0
        have heq0 : (Finset.univ.filter fun v => part v = x₀).card = 0 := by omega
        exact hx₀_odd (heq0 ▸ ⟨0, rfl⟩)
      obtain ⟨v₀, hv₀_mem⟩ := Finset.card_pos.mp hpos₀
      have hpv₀ : part v₀ = x₀ := (Finset.mem_filter.mp hv₀_mem).2
      have hv₀_card3 : (Finset.univ.filter fun v => part v = part v₀).card ≤ 3 := by
        have hle4 := hpart (part v₀)
        have hodd : ¬ Even (Finset.univ.filter fun v => part v = part v₀).card := hpv₀.symm ▸ hx₀_odd
        by_contra hgt3
        have h4 : (Finset.univ.filter fun v => part v = part v₀).card = 4 := by omega
        exact hodd (h4 ▸ ⟨2, rfl⟩)
      obtain ⟨u₁, hv₀u₁, hconn', hdeg_u₁'⟩ := connected_erase_two_regular G hconn hreg v₀
      let V' := ({v₀}ᶜ : Set V)
      let G' : SimpleGraph V' := G.induce V'
      have hcard' : Fintype.card V' = Fintype.card V - 1 := card_compl_singleton v₀
      have hdeg2' : ∀ x : V', G'.degree x ≤ 2 := fun x => by
        rw [SimpleGraph.degree]
        have hsub : (G'.neighborFinset x).image Subtype.val ⊆ G.neighborFinset x.1 := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
          exact (G.mem_neighborFinset x.1 y.1).mpr ((G'.mem_neighborFinset x y).mp hy)
        rw [← Finset.card_image_of_injective _ Subtype.val_injective]
        exact (Finset.card_le_card hsub).trans (by rw [← SimpleGraph.degree]; exact hdeg2 x.1)
      let u₁' : V' := ⟨u₁, hv₀u₁.ne.symm⟩
      obtain ⟨M', hM'sub, hM'match, hM'even, _⟩ :=
        exists_matching_of_deg_le_one (Fintype.card V - 1) V' G' hcard' hconn' hdeg2' u₁' hdeg_u₁'
      have hEv' : Even (Fintype.card V - 1) := by
        rcases Nat.even_or_odd (Fintype.card V) with h | ⟨m, hm⟩
        · exact False.elim (hEv h)
        · exact ⟨m, by omega⟩
      have hM'cov := hM'even hEv'
      let M₁ : SimpleGraph V :=
        { Adj := fun a b => ∃ (ha : a ∈ V') (hb : b ∈ V'), M'.Adj ⟨a, ha⟩ ⟨b, hb⟩
          symm := ⟨fun _ _ ⟨ha, hb, hab⟩ => ⟨hb, ha, hab.symm⟩⟩
          loopless := ⟨fun _ ⟨_, _, hab⟩ => hab.ne rfl⟩ }
      have hM₁sub : ∀ a b, M₁.Adj a b → G.Adj a b := fun a b ⟨ha, hb, hab⟩ =>
        hM'sub ⟨a, ha⟩ ⟨b, hb⟩ hab
      have hM₁match : IsMatching M₁ := fun a b c ⟨ha, hb, hab⟩ ⟨_, hc, hac⟩ =>
        congrArg Subtype.val (hM'match ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ hab hac)
      have hM₁_iso : ∀ w, ¬ M₁.Adj v₀ w := fun _ ⟨ha, _, _⟩ => ha rfl
      obtain ⟨MB, hMBmatch, hMB_iso, hMBbal⟩ :=
        exists_block_matching part hpart (some v₀) (fun a ha => by cases ha; exact hv₀_card3)
      obtain ⟨f₀, hf₀1, hf₀B⟩ := union_matchings_two_colorable M₁ MB hM₁match hMBmatch
      -- Recolor isolated vertex v₀ to !f₀ u₁
      let f : V → Bool := fun v => if v = v₀ then !f₀ u₁ else f₀ v
      have hf1 : ∀ a b, M₁.Adj a b → f a ≠ f b := by
        intro a b hab
        have ha : a ≠ v₀ := fun h => hM₁_iso b (h ▸ hab)
        have hb : b ≠ v₀ := fun h => hM₁_iso a (h ▸ hab.symm)
        simp only [f, if_neg ha, if_neg hb]
        exact hf₀1 a b hab
      have hfB : ∀ a b, MB.Adj a b → f a ≠ f b := by
        intro a b hab
        have ha : a ≠ v₀ := fun h => hMB_iso v₀ rfl b (h ▸ hab)
        have hb : b ≠ v₀ := fun h => hMB_iso v₀ rfl a (h ▸ hab.symm)
        simp only [f, if_neg ha, if_neg hb]
        exact hf₀B a b hab
      have hopp : ∀ v : V, G.degree v = 2 → ∃ w : V, G.Adj v w ∧ f v ≠ f w := by
        intro v _
        by_cases hv0 : v = v₀
        · subst hv0
          refine ⟨u₁, hv₀u₁, ?_⟩
          simp [f, hv₀u₁.ne.symm]
        · obtain ⟨w, hw⟩ := hM'cov ⟨v, hv0⟩
          have hvw : M₁.Adj v w.1 := ⟨hv0, w.2, hw⟩
          exact ⟨w.1, hM₁sub v w.1 hvw, hf1 v w.1 hvw⟩
      exact strong_four_color_of_balanced_split G part f (hmatch_of_opp f hopp) (hMBbal f hfB)

