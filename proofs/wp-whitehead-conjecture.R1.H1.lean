import OMAReductions.R_wp_whitehead_conjecture_R1

/-!
# Proof of `wp-whitehead-conjecture.R1.H1` (Cockcroft's 1954 Theorem: At Most One 2-Cell)

We prove that every connected proper positive-dimensional subcomplex `E` of a 2-dimensional
aspherical CW complex `C` with at most one 2-cell (`Subsingleton (CWComplex.cell C 2)`) is
aspherical (`∀ n ≥ 2, ∀ x : E, Subsingleton (π_ n E x)`).

The proof splits into two cases according to whether `E` contains a 2-cell of `C`:
1. **Case A (`∃ j₂ : cell C 2, j₂ ∈ E.I 2`)**: Since `Subsingleton (cell C 2)` and
   `skeleton C 2 = C`, `C \ E` contains only 0-cells and 1-cells. Because `E` is a connected
   CW complex, `E` is path-connected, so we construct a continuous retraction `r : C → E` sending
   0-cells outside `E` to a basepoint `x₀ ∈ E` and 1-cells outside `E` along paths in `E` between
   the retracted endpoints. Thus `π_ n E x` retracts onto `π_ n C x` and vanishes for `n ≥ 2`.
2. **Case B (`∀ j₂ : cell C 2, j₂ ∉ E.I 2`)**: Then `E` is a 1-dimensional CW complex. Any
   `f : Ω^ (Fin n) E x` (`n ≥ 2`) has compact connected image, which meets only finitely many
   open cells of `E` and thus factors through a finite connected 1-dimensional CW subcomplex
   `G ⊆ E`. We construct the explicit universal covering tree `T` of `G` embedded in `ℓ¹` of
   reduced walks, prove that `p : T → G` is a covering map and `T` is contractible, lift `f` to
   `T` via `IsCoveringMap.existsUnique_continuousMap_lifts`, use connectedness of `Cube.boundary (Fin n)`
   for `n ≥ 2` to keep the lift constant on the boundary, and contract it rel boundary in `T`.
-/

namespace WhiteheadH1

open scoped unitInterval Topology Topology.Homotopy
open Metric Set Topology RelCWComplex

/- ### Part 1: Homotopy Group, Cube, and Contractible Covering Helpers -/

private lemma subsingleton_pi_of_retract {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (i : C(Y, Z)) (r : C(Z, Y)) (hri : ∀ y : Y, r (i y) = y)
    {n : ℕ} {x : Y} (hZ : Subsingleton (π_ n Z (i x))) :
    Subsingleton (π_ n Y x) := by
  refine ⟨fun q₁ q₂ => Quotient.inductionOn₂ q₁ q₂ fun f₁ f₂ => Quotient.sound ?_⟩
  let g₁ : Ω^ (Fin n) Z (i x) :=
    ⟨i.comp f₁.1, fun y hy => by simp [f₁.2 y hy]⟩
  let g₂ : Ω^ (Fin n) Z (i x) :=
    ⟨i.comp f₂.1, fun y hy => by simp [f₂.2 y hy]⟩
  have hq : (⟦g₁⟧ : π_ n Z (i x)) = ⟦g₂⟧ := @Subsingleton.elim (π_ n Z (i x)) hZ _ _
  obtain ⟨H⟩ := Quotient.exact hq
  refine ⟨{
    toFun := fun p => r (H p)
    continuous_toFun := r.continuous.comp H.continuous
    map_zero_left := fun y => by
      change r (H (0, y)) = f₁ y
      rw [H.apply_zero]
      exact hri (f₁ y)
    map_one_left := fun y => by
      change r (H (1, y)) = f₂ y
      rw [H.apply_one]
      exact hri (f₂ y)
    prop' := fun t y hy => by
      have hH : H (t, y) = g₁ y := H.prop' t y hy
      change r (H (t, y)) = f₁ y
      rw [hH]
      exact hri (f₁ y)
  }⟩

private lemma subsingleton_pi_of_contractible {T : Type*} [TopologicalSpace T]
    (H : C(I × T, T)) (r₀ : T)
    (hH0 : ∀ a : T, H (0, a) = a) (hH1 : ∀ a : T, H (1, a) = r₀)
    {n : ℕ} (hn : 1 ≤ n) (x₀ : T) :
    Subsingleton (π_ n T x₀) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  -- For `y : I^(Fin n)`, `m y = sup_i |2 * y i - 1| ∈ [0, 1]` and `y ∈ Cube.boundary (Fin n) ↔ m y = 1`.
  let m : (I^(Fin n)) → ℝ := fun y =>
    Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n => |2 * (y i : ℝ) - 1|)
  have hm_cont : Continuous m := by
    have hsup_cont : ∀ (s : Finset (Fin n)) (hs : s.Nonempty),
        Continuous (fun y : I^(Fin n) => s.sup' hs (fun i : Fin n => |2 * (y i : ℝ) - 1|)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
      | insert a s ha ih =>
        intro _
        by_cases hs : s.Nonempty
        · have heq : (fun y : I^(Fin n) => (insert a s).sup' (Finset.insert_nonempty a s) (fun i => |2 * (y i : ℝ) - 1|)) =
              fun y => max |2 * (y a : ℝ) - 1| (s.sup' hs (fun i => |2 * (y i : ℝ) - 1|)) := by
            ext y; exact Finset.sup'_insert hs _
          rw [heq]
          exact (continuous_abs.comp ((continuous_const.mul (continuous_subtype_val.comp (continuous_apply a))).sub continuous_const)).max (ih hs)
        · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
          subst hs0
          have heq : (fun y : I^(Fin n) => (insert a (∅ : Finset (Fin n))).sup' (Finset.insert_nonempty a ∅) (fun i => |2 * (y i : ℝ) - 1|)) =
              fun y => |2 * (y a : ℝ) - 1| := by
            ext y
            change ({a} : Finset (Fin n)).sup' (Finset.singleton_nonempty a) (fun i => |2 * (y i : ℝ) - 1|) = _
            exact Finset.sup'_singleton _
          rw [heq]
          exact continuous_abs.comp ((continuous_const.mul (continuous_subtype_val.comp (continuous_apply a))).sub continuous_const)
    exact hsup_cont Finset.univ Finset.univ_nonempty
  have hm_nonneg : ∀ y, 0 ≤ m y := fun y =>
    le_trans (abs_nonneg _) (Finset.le_sup' (fun i : Fin n => |2 * (y i : ℝ) - 1|) (Finset.mem_univ ⟨0, hn⟩))
  have hm_le_one : ∀ y, m y ≤ 1 := fun y => by
    refine Finset.sup'_le _ _ fun i _ => ?_
    have h0 : (0 : ℝ) ≤ (y i : ℝ) := (y i).2.1
    have h1 : (y i : ℝ) ≤ 1 := (y i).2.2
    rw [abs_le]; constructor <;> linarith
  have hm_eq_one_of_bd : ∀ y ∈ Cube.boundary (Fin n), m y = 1 := by
    rintro y ⟨i, hi | hi⟩
    · refine le_antisymm (hm_le_one y) ?_
      calc (1 : ℝ) = |2 * (y i : ℝ) - 1| := by rw [hi]; norm_num
        _ ≤ m y := Finset.le_sup' (fun j : Fin n => |2 * (y j : ℝ) - 1|) (Finset.mem_univ i)
    · refine le_antisymm (hm_le_one y) ?_
      calc (1 : ℝ) = |2 * (y i : ℝ) - 1| := by rw [hi]; norm_num
        _ ≤ m y := Finset.le_sup' (fun j : Fin n => |2 * (y j : ℝ) - 1|) (Finset.mem_univ i)
  have hbd_of_hm_eq_one : ∀ y, m y = 1 → y ∈ Cube.boundary (Fin n) := by
    intro y hy
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin n => |2 * (y i : ℝ) - 1|)
    have habs : |2 * (y i : ℝ) - 1| = 1 := by linarith
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs with h1 | h1
    · exact ⟨i, Or.inr (Subtype.ext (show (y i : ℝ) = 1 by linarith))⟩
    · exact ⟨i, Or.inl (Subtype.ext (show (y i : ℝ) = 0 by linarith))⟩
  -- Define `s(t, y) = min(1, 2 * t * (1 - m y)) ∈ I` and `y'(t, y) ∈ I^(Fin n)`
  let sFun : I × (I^(Fin n)) → I := fun p =>
    ⟨min 1 (2 * (p.1 : ℝ) * (1 - m p.2)),
      le_min zero_le_one (mul_nonneg (mul_nonneg (by norm_num) p.1.2.1) (sub_nonneg.mpr (hm_le_one p.2))),
      min_le_left _ _⟩
  have hsFun_cont : Continuous sFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_const.min ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_const.sub (hm_cont.comp continuous_snd)))
  let sc : I × (I^(Fin n)) → ℝ := fun p =>
    (1 - (p.1 : ℝ)) + (p.1 : ℝ) / max (m p.2) (1 / 2)
  have hdenom_pos : ∀ y, (0 : ℝ) < max (m y) (1 / 2) := fun y =>
    lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hsc_cont : Continuous sc := by
    refine (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add ?_
    exact (continuous_subtype_val.comp continuous_fst).div
      ((hm_cont.comp continuous_snd).max continuous_const)
      (fun p => (hdenom_pos p.2).ne')
  have hsc_nonneg : ∀ p, 0 ≤ sc p := fun p =>
    add_nonneg (sub_nonneg.mpr p.1.2.2) (div_nonneg p.1.2.1 (hdenom_pos p.2).le)
  have hsc_mul_le : ∀ p, sc p * m p.2 ≤ 1 := fun p => by
    have ht0 : 0 ≤ (p.1 : ℝ) := p.1.2.1
    have ht1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
    have hm0 : 0 ≤ m p.2 := hm_nonneg p.2
    have hm1 : m p.2 ≤ 1 := hm_le_one p.2
    have hdiv : m p.2 / max (m p.2) (1 / 2) ≤ 1 :=
      (div_le_one (hdenom_pos p.2)).mpr (le_max_left _ _)
    have hmul : (p.1 : ℝ) * (m p.2 / max (m p.2) (1 / 2)) ≤ (p.1 : ℝ) :=
      mul_le_of_le_one_right ht0 hdiv
    have h1 : (1 - (p.1 : ℝ)) * m p.2 ≤ 1 - (p.1 : ℝ) :=
      mul_le_of_le_one_right (sub_nonneg.mpr ht1) hm1
    calc sc p * m p.2 = (1 - (p.1 : ℝ)) * m p.2 + (p.1 : ℝ) * (m p.2 / max (m p.2) (1 / 2)) := by
          dsimp only [sc]; ring
      _ ≤ (1 - (p.1 : ℝ)) + (p.1 : ℝ) := add_le_add h1 hmul
      _ = 1 := by ring
  let yPrime : I × (I^(Fin n)) → (I^(Fin n)) := fun p i =>
    ⟨(1 + sc p * (2 * (p.2 i : ℝ) - 1)) / 2, by
      have habs : |sc p * (2 * (p.2 i : ℝ) - 1)| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg (hsc_nonneg p)]
        calc sc p * |2 * (p.2 i : ℝ) - 1| ≤ sc p * m p.2 :=
              mul_le_mul_of_nonneg_left (Finset.le_sup' (f := fun j : Fin n => |2 * (p.2 j : ℝ) - 1|) (Finset.mem_univ i)) (hsc_nonneg p)
          _ ≤ 1 := hsc_mul_le p
      have hle := abs_le.mp habs
      constructor <;> linarith⟩
  have hyPrime_cont : Continuous yPrime := by
    refine continuous_pi fun i => Continuous.subtype_mk ?_ _
    exact (continuous_const.add (hsc_cont.mul
      ((continuous_const.mul (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))).sub
        continuous_const))).div_const 2
  -- Show every `f : Ω^ (Fin n) T x₀` is homotopic to `GenLoop.const`
  have hnull : ∀ f : Ω^ (Fin n) T x₀, GenLoop.Homotopic f GenLoop.const := by
    intro f
    let mid : Ω^ (Fin n) T x₀ :=
      ⟨⟨fun y => H (sFun (1, y), x₀), H.continuous.comp
        ((hsFun_cont.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const)⟩,
        fun y hy => by
          have hs0 : sFun (1, y) = 0 := Subtype.ext (by simp [sFun, hm_eq_one_of_bd y hy])
          simp [hs0, hH0]⟩
    have h1 : GenLoop.Homotopic f mid := ⟨{
      toFun := fun p => H (sFun p, f (yPrime p))
      continuous_toFun := H.continuous.comp (hsFun_cont.prodMk (f.1.continuous.comp hyPrime_cont))
      map_zero_left := fun y => by
        have hs0 : sFun (0, y) = 0 := Subtype.ext (by simp [sFun])
        have hyp : yPrime (0, y) = y := by
          ext i; change (1 + ((1 - 0) + 0 / max (m y) (1 / 2)) * (2 * (y i : ℝ) - 1)) / 2 = (y i : ℝ); ring
        change H (sFun (0, y), f (yPrime (0, y))) = f y
        rw [hs0, hyp, hH0]
      map_one_left := fun y => by
        change H (sFun (1, y), f (yPrime (1, y))) = H (sFun (1, y), x₀)
        by_cases hhalf : m y ≤ 1 / 2
        · have hs1 : sFun (1, y) = 1 := Subtype.ext (by
            change min 1 (2 * 1 * (1 - m y)) = 1
            exact min_eq_left (by linarith))
          rw [hs1, hH1, hH1]
        · push_neg at hhalf
          have hmax : max (m y) (1 / 2) = m y := max_eq_left hhalf.le
          have hsc1 : sc (1, y) = 1 / m y := by
            change (1 - 1) + 1 / max (m y) (1 / 2) = 1 / m y
            rw [hmax]; ring
          have hmpos : 0 < m y := lt_trans (by norm_num) hhalf
          have hbd : yPrime (1, y) ∈ Cube.boundary (Fin n) := by
            obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin n => |2 * (y i : ℝ) - 1|)
            have hmy : |2 * (y i : ℝ) - 1| = m y := hi.symm
            have hval : |2 * (yPrime (1, y) i : ℝ) - 1| = 1 := by
              have hcalc : 2 * (yPrime (1, y) i : ℝ) - 1 = (1 / m y) * (2 * (y i : ℝ) - 1) := by
                change 2 * ((1 + sc (1, y) * (2 * (y i : ℝ) - 1)) / 2) - 1 = _
                rw [hsc1]; ring
              rw [hcalc, abs_mul, abs_of_pos (one_div_pos.mpr hmpos), hmy, one_div_mul_cancel hmpos.ne']
            rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hval with h1' | h1'
            · exact ⟨i, Or.inr (Subtype.ext (show (yPrime (1, y) i : ℝ) = 1 by linarith))⟩
            · exact ⟨i, Or.inl (Subtype.ext (show (yPrime (1, y) i : ℝ) = 0 by linarith))⟩
          rw [show f (yPrime (1, y)) = x₀ from f.2 _ hbd]
      prop' := fun t y hy => by
        have hm1 : m y = 1 := hm_eq_one_of_bd y hy
        have hs0 : sFun (t, y) = 0 := Subtype.ext (by simp [sFun, hm1])
        have hsc1 : sc (t, y) = 1 := by
          dsimp only [sc]
          rw [hm1, max_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1)]
          ring
        have hyp : yPrime (t, y) = y := by
          ext i
          change (1 + sc (t, y) * (2 * (y i : ℝ) - 1)) / 2 = (y i : ℝ)
          rw [hsc1]; ring
        change H (sFun (t, y), f (yPrime (t, y))) = f y
        rw [hs0, hyp, hH0]
    }⟩
    let s2 : I × (I^(Fin n)) → I := fun p =>
      ⟨(1 - (p.1 : ℝ)) * (sFun (1, p.2) : ℝ),
        mul_nonneg (sub_nonneg.mpr p.1.2.2) (sFun (1, p.2)).2.1,
        mul_le_one₀ (sub_le_self 1 p.1.2.1) (sFun (1, p.2)).2.1 (sFun (1, p.2)).2.2⟩
    have hs2_cont : Continuous s2 :=
      Continuous.subtype_mk ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp (hsFun_cont.comp (continuous_const.prodMk continuous_snd)))) _
    have h2 : GenLoop.Homotopic mid GenLoop.const := ⟨{
      toFun := fun p => H (s2 p, x₀)
      continuous_toFun := H.continuous.comp (hs2_cont.prodMk continuous_const)
      map_zero_left := fun y => by
        have h0 : s2 (0, y) = sFun (1, y) := Subtype.ext (by change (1 - 0) * (sFun (1, y) : ℝ) = _; ring)
        change H (s2 (0, y), x₀) = H (sFun (1, y), x₀)
        rw [h0]
      map_one_left := fun y => by
        have h1 : s2 (1, y) = 0 := Subtype.ext (by change (1 - 1) * (sFun (1, y) : ℝ) = 0; ring)
        change H (s2 (1, y), x₀) = x₀
        rw [h1, hH0]
      prop' := fun t y hy => by
        have hs0 : (sFun (1, y) : ℝ) = 0 := by simp [sFun, hm_eq_one_of_bd y hy]
        have h0 : s2 (t, y) = 0 := Subtype.ext (by change (1 - (t : ℝ)) * (sFun (1, y) : ℝ) = 0; rw [hs0, mul_zero])
        change H (s2 (t, y), x₀) = H (sFun (1, y), x₀)
        rw [h0, show sFun (1, y) = 0 from Subtype.ext hs0]
    }⟩
    exact h1.trans h2
  refine ⟨fun q₁ q₂ => Quotient.inductionOn₂ q₁ q₂ fun f₁ f₂ => Quotient.sound ?_⟩
  exact (hnull f₁).trans (hnull f₂).symm

private lemma isConnected_cube_boundary {n : ℕ} (hn : 2 ≤ n) :
    IsConnected (Cube.boundary (Fin n)) := by
  have h0mem : (0 : I^(Fin n)) ∈ Cube.boundary (Fin n) := ⟨⟨0, by omega⟩, Or.inl rfl⟩
  refine IsPathConnected.isConnected ⟨0, h0mem, ?_⟩
  intro y hy
  rcases hy with ⟨i, hi⟩
  -- Pick `j ≠ i` since `2 ≤ n`
  have hex_j : ∃ j : Fin n, j ≠ i := by
    by_cases hi0 : i = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, fun h => by rw [hi0] at h; have hv := congrArg Fin.val h; simp at hv⟩
    · exact ⟨⟨0, by omega⟩, Ne.symm hi0⟩
  obtain ⟨j, hji⟩ := hex_j
  -- Intermediate point `z` equal to `y i` at coordinate `i` and `0` everywhere else
  let z : I^(Fin n) := fun k => if k = i then y i else 0
  have hzmem : z ∈ Cube.boundary (Fin n) := ⟨i, by simp [z, hi]⟩
  -- Path 1: `z` to `y` keeping coordinate `i` fixed at `y i`
  have hzy : JoinedIn (Cube.boundary (Fin n)) z y := by
    refine ⟨{
      toFun := fun t k => if k = i then y i else
        ⟨(t : ℝ) * (y k : ℝ), mul_nonneg t.2.1 (y k).2.1, mul_le_one₀ t.2.2 (y k).2.1 (y k).2.2⟩
      continuous_toFun := continuous_pi fun k => by
        by_cases hki : k = i
        · simp only [hki, ↓reduceIte]; exact continuous_const
        · simp only [hki, ↓reduceIte]
          exact Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _
      source' := by ext k; by_cases hki : k = i <;> simp [z, hki]
      target' := by ext k; by_cases hki : k = i <;> simp [hki]
    }, fun t => ⟨i, by simp [hi]⟩⟩
  -- Path 2: `0` to `z` keeping coordinate `j` fixed at `0`
  have h0z : JoinedIn (Cube.boundary (Fin n)) 0 z := by
    refine ⟨{
      toFun := fun t k => if k = i then
        ⟨(t : ℝ) * (y i : ℝ), mul_nonneg t.2.1 (y i).2.1, mul_le_one₀ t.2.2 (y i).2.1 (y i).2.2⟩
        else 0
      continuous_toFun := continuous_pi fun k => by
        by_cases hki : k = i
        · simp only [hki, ↓reduceIte]
          exact Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _
        · simp only [hki, ↓reduceIte]; exact continuous_const
      source' := by ext k; by_cases hki : k = i <;> simp [hki]
      target' := by ext k; by_cases hki : k = i <;> simp [z, hki]
    }, fun t => ⟨j, Or.inl (by simp [hji])⟩⟩
  exact h0z.trans hzy

private lemma contractibleSpace_cube (n : ℕ) : ContractibleSpace (I^(Fin n)) := by
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨0, ⟨{
    toFun := fun p i => ⟨(1 - (p.1 : ℝ)) * (p.2 i : ℝ),
      mul_nonneg (sub_nonneg.mpr p.1.2.2) (p.2 i).2.1,
      mul_le_one₀ (sub_le_self 1 p.1.2.1) (p.2 i).2.1 (p.2 i).2.2⟩
    continuous_toFun := continuous_pi fun i => Continuous.subtype_mk
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))) _
    map_zero_left := fun y => by ext i; change (1 - 0) * (y i : ℝ) = (y i : ℝ); ring
    map_one_left := fun y => by ext i; change (1 - 1) * (y i : ℝ) = 0; ring
  }⟩⟩

private lemma locallyPathConnectedSpace_cube (n : ℕ) : LocallyPathConnectedSpace (I^(Fin n)) := by
  let S : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)
  have hSconv : Convex ℝ S := convex_pi fun _ _ => convex_Icc 0 1
  haveI : LocallyPathConnectedSpace S := hSconv.locallyPathConnectedSpace
  let e : (I^(Fin n)) ≃ₜ S := {
    toFun := fun y => ⟨fun i => (y i : ℝ), fun i _ => (y i).2⟩
    invFun := fun y i => ⟨y.1 i, y.2 i trivial⟩
    left_inv := fun y => by ext i; rfl
    right_inv := fun y => by ext i; rfl
    continuous_toFun := Continuous.subtype_mk
      (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)) _
    continuous_invFun := continuous_pi fun i =>
      Continuous.subtype_mk ((continuous_apply i).comp continuous_subtype_val) _
  }
  exact e.isOpenEmbedding.locallyPathConnectedSpace

private lemma subsingleton_pi_of_covering_contractible {T Y : Type*}
    [TopologicalSpace T] [TopologicalSpace Y]
    {p : T → Y} (cov : IsCoveringMap p)
    (H : C(I × T, T)) (r₀ : T)
    (hH0 : ∀ a : T, H (0, a) = a) (hH1 : ∀ a : T, H (1, a) = r₀)
    {n : ℕ} (hn : 2 ≤ n) {y₀ : Y} {x₀ : T} (hx₀ : p x₀ = y₀) :
    Subsingleton (π_ n Y y₀) := by
  haveI : ContractibleSpace (I^(Fin n)) := contractibleSpace_cube n
  haveI : SimplyConnectedSpace (I^(Fin n)) := SimplyConnectedSpace.ofContractible _
  haveI : LocallyPathConnectedSpace (I^(Fin n)) := locallyPathConnectedSpace_cube n
  have h0bd : (0 : I^(Fin n)) ∈ Cube.boundary (Fin n) := ⟨⟨0, by omega⟩, Or.inl rfl⟩
  have hnull : ∀ f : Ω^ (Fin n) Y y₀, GenLoop.Homotopic f GenLoop.const := by
    intro f
    have hfx₀ : p x₀ = f.1 0 := hx₀.trans (f.2 0 h0bd).symm
    obtain ⟨fLift, ⟨hfL0, hfLp⟩, _⟩ := cov.existsUnique_continuousMap_lifts f.1 0 x₀ hfx₀
    -- On `Cube.boundary (Fin n)`, `fLift` maps into the discrete fiber `p ⁻¹' {y₀}`, hence is constant `x₀`!
    have hbd_const : ∀ y ∈ Cube.boundary (Fin n), fLift y = x₀ := by
      haveI : DiscreteTopology (p ⁻¹' {y₀}) := (cov y₀).discreteTopology_fiber
      let g : Cube.boundary (Fin n) → p ⁻¹' {y₀} := fun y =>
        ⟨fLift y.1, by
          change p (fLift y.1) = y₀
          have := congrFun hfLp y.1
          simpa [Function.comp] using this.trans (f.2 y.1 y.2)⟩
      have hg_cont : Continuous g :=
        Continuous.subtype_mk (fLift.continuous.comp continuous_subtype_val) _
      haveI : PreconnectedSpace (Cube.boundary (Fin n)) :=
        isPreconnected_iff_preconnectedSpace.mp (isConnected_cube_boundary hn).isPreconnected
      intro y hy
      have hpre : IsPreconnected (Set.range g) := isPreconnected_range hg_cont
      have hsub : (Set.range g).Subsingleton := fun a ha b hb => by
        by_contra hne
        obtain ⟨_, -, hz1, hz2⟩ := isPreconnected_closed_iff.mp hpre {a} {a}ᶜ
          (isClosed_discrete _) (isClosed_discrete _)
          (fun z _ => by by_cases h : z = a; exact Or.inl h; exact Or.inr h)
          ⟨a, ha, rfl⟩ ⟨b, hb, Ne.symm hne⟩
        exact hz2 hz1
      have hgy : g ⟨y, hy⟩ = g ⟨0, h0bd⟩ := hsub ⟨⟨y, hy⟩, rfl⟩ ⟨⟨0, h0bd⟩, rfl⟩
      exact (congrArg Subtype.val hgy).trans hfL0
    let fGen : Ω^ (Fin n) T x₀ := ⟨fLift, hbd_const⟩
    have hsubT : Subsingleton (π_ n T x₀) :=
      subsingleton_pi_of_contractible H r₀ hH0 hH1 (by omega) x₀
    have hq : (⟦fGen⟧ : π_ n T x₀) = ⟦GenLoop.const⟧ := @Subsingleton.elim (π_ n T x₀) hsubT _ _
    obtain ⟨K⟩ := Quotient.exact hq
    refine ⟨{
      toFun := fun q => p (K q)
      continuous_toFun := cov.continuous.comp K.continuous
      map_zero_left := fun y => by
        change p (K (0, y)) = f y
        rw [K.apply_zero]
        exact congrFun hfLp y
      map_one_left := fun y => by
        change p (K (1, y)) = y₀
        rw [K.apply_one]
        exact hx₀
      prop' := fun t y hy => by
        have hK : K (t, y) = fGen y := K.prop' t y hy
        change p (K (t, y)) = f y
        rw [hK]
        exact congrFun hfLp y
    }⟩
  refine ⟨fun q₁ q₂ => Quotient.inductionOn₂ q₁ q₂ fun f₁ f₂ => Quotient.sound ?_⟩
  exact (hnull f₁).trans (hnull f₂).symm

/- ### Part 2: CW Complex Basic Helpers -/

private lemma isEmpty_cell_of_skeleton_eq {X : Type*} [TopologicalSpace X] [T2Space X]
    {C : Set X} [CWComplex C]
    {d k : ℕ} (hskel : (skeleton C d : Set X) = C) (hdk : d < k) :
    IsEmpty (cell C k) := by
  refine ⟨fun j => ?_⟩
  have h0 : map (C := C) k j 0 ∈ openCell (C := C) k j := ⟨0, Metric.mem_ball_self zero_lt_one, rfl⟩
  have hC : map (C := C) k j 0 ∈ (skeleton C d : Set X) := by
    rw [hskel]
    exact openCell_subset_complex k j h0
  have hlt : (d : ℕ∞) < (k : ℕ) := by exact_mod_cast hdk
  exact Set.disjoint_left.mp (disjoint_skeleton_openCell hlt) hC h0

private lemma isPathConnected_closedCell {X : Type*} [TopologicalSpace X] {C : Set X} [CWComplex C]
    (n : ℕ) (j : cell C n) : IsPathConnected (closedCell (C := C) n j) := by
  have hcb : IsPathConnected (Metric.closedBall (0 : Fin n → ℝ) 1) :=
    (convex_closedBall (0 : Fin n → ℝ) 1).isPathConnected (Metric.nonempty_closedBall.mpr zero_le_one)
  exact hcb.image' (continuousOn n j)

private lemma isPathConnected_of_isConnected_cw {X : Type*} [TopologicalSpace X] [T2Space X]
    {C : Set X} [CWComplex C] (hconn : IsConnected C) :
    IsPathConnected C := by
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  let P : Set X := {y ∈ C | JoinedIn C x₀ y}
  have hPC : P ⊆ C := fun _ hy => hy.1
  have hPcl : IsClosed P := by
    refine (CWComplex.closed C P hPC).mpr fun n j => ?_
    by_cases hne : (P ∩ closedCell (C := C) n j).Nonempty
    · obtain ⟨z, hzP, hzK⟩ := hne
      have hKsub : closedCell (C := C) n j ⊆ P := fun w hwK => by
        refine ⟨closedCell_subset_complex n j hwK, ?_⟩
        obtain ⟨γ, hγ⟩ := (isPathConnected_closedCell n j).joinedIn z hzK w hwK
        exact hzP.2.trans ⟨γ, fun t => closedCell_subset_complex n j (hγ t)⟩
      rw [Set.inter_eq_right.mpr hKsub]
      exact isClosed_closedCell
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact isClosed_empty
  have hQcl : IsClosed (C \ P) := by
    refine (CWComplex.closed C (C \ P) Set.sdiff_subset).mpr fun n j => ?_
    by_cases hne : (P ∩ closedCell (C := C) n j).Nonempty
    · obtain ⟨z, hzP, hzK⟩ := hne
      have hKsub : closedCell (C := C) n j ⊆ P := fun w hwK => by
        refine ⟨closedCell_subset_complex n j hwK, ?_⟩
        obtain ⟨γ, hγ⟩ := (isPathConnected_closedCell n j).joinedIn z hzK w hwK
        exact hzP.2.trans ⟨γ, fun t => closedCell_subset_complex n j (hγ t)⟩
      have hemp : (C \ P) ∩ closedCell (C := C) n j = ∅ := by
        ext w; simp only [Set.mem_inter_iff, Set.mem_diff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, hnP⟩, hwK⟩; exact hnP (hKsub hwK)
      rw [hemp]; exact isClosed_empty
    · have hKsub : closedCell (C := C) n j ⊆ C \ P := fun w hwK =>
        ⟨closedCell_subset_complex n j hwK, fun hwP => hne ⟨w, hwP, hwK⟩⟩
      rw [Set.inter_eq_right.mpr hKsub]
      exact isClosed_closedCell
  have hCsubP : C ⊆ P := by
    intro y hy
    by_contra hyP
    have hsub : C ⊆ P ∪ (C \ P) := fun z hz => by
      by_cases hzP : z ∈ P; exact Or.inl hzP; exact Or.inr ⟨hz, hzP⟩
    have hne1 : (C ∩ P).Nonempty := ⟨x₀, hx₀, hx₀, JoinedIn.refl hx₀⟩
    have hne2 : (C ∩ (C \ P)).Nonempty := ⟨y, hy, hy, hyP⟩
    obtain ⟨_, -, hzP, -, hznP⟩ :=
      isPreconnected_closed_iff.mp hconn.isPreconnected P (C \ P) hPcl hQcl hsub hne1 hne2
    exact hznP hzP
  exact ⟨x₀, hx₀, fun y hy => (hCsubP hy).2⟩

private lemma continuous_of_continuous_on_closedCell {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] {C : Set X} [CWComplex C] (r : C → Y)
    (hr : ∀ (n : ℕ) (j : cell C n),
      Continuous (fun u : Metric.closedBall (0 : Fin n → ℝ) 1 =>
        r ⟨map (C := C) n j u.1, closedCell_subset_complex n j ⟨u.1, u.2, rfl⟩⟩)) :
    Continuous r := by
  rw [continuous_iff_isClosed]
  intro F hF
  let A : Set X := Subtype.val '' (r ⁻¹' F)
  have hAC : A ⊆ C := fun _ ⟨x, _, hx⟩ => hx ▸ x.2
  have hAcl : IsClosed A := by
    refine (CWComplex.closed C A hAC).mpr fun n j => ?_
    let g : Metric.closedBall (0 : Fin n → ℝ) 1 → Y := fun u =>
      r ⟨map (C := C) n j u.1, closedCell_subset_complex n j ⟨u.1, u.2, rfl⟩⟩
    have hS_compact : IsCompact (Subtype.val '' (g ⁻¹' F)) := by
      have hpre_cl : IsClosed (g ⁻¹' F) := hF.preimage (hr n j)
      haveI : CompactSpace (Metric.closedBall (0 : Fin n → ℝ) 1) :=
        isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Fin n → ℝ) 1)
      exact hpre_cl.isCompact.image continuous_subtype_val
    have heq : A ∩ closedCell (C := C) n j = map (C := C) n j '' (Subtype.val '' (g ⁻¹' F)) := by
      ext z
      simp only [A, g, Set.mem_inter_iff, Set.mem_image, Set.mem_preimage, Subtype.exists]
      constructor
      · rintro ⟨⟨x, hxC, hrx, rfl⟩, ⟨u, hu, hmu⟩⟩
        refine ⟨u, ⟨u, hu, ?_, rfl⟩, hmu⟩
        have hxe : (⟨map (C := C) n j u, closedCell_subset_complex n j ⟨u, hu, rfl⟩⟩ : C) = ⟨x, hxC⟩ :=
          Subtype.ext hmu
        rwa [hxe]
      · rintro ⟨u, ⟨u', hu', hru', rfl⟩, rfl⟩
        exact ⟨⟨map (C := C) n j u', closedCell_subset_complex n j ⟨u', hu', rfl⟩, hru', rfl⟩,
          ⟨u', hu', rfl⟩⟩
    rw [heq]
    have hsub_cb : Subtype.val '' (g ⁻¹' F) ⊆ Metric.closedBall (0 : Fin n → ℝ) 1 :=
      fun _ ⟨u, _, hu⟩ => hu ▸ u.2
    exact (hS_compact.image_of_continuousOn ((continuousOn (C := C) n j).mono hsub_cb)).isClosed
  have hpre : r ⁻¹' F = Subtype.val ⁻¹' A := by
    ext ⟨x, hx⟩
    simp only [A, Set.mem_preimage, Set.mem_image, Subtype.exists]
    constructor
    · intro h; exact ⟨x, hx, h, rfl⟩
    · rintro ⟨y, hy, hry, heq⟩; subst heq; exact hry
  rw [hpre]
  exact hAcl.preimage continuous_subtype_val

/- ### Part 3: Case A — `E` Contains the Unique 2-Cell of `C` -/

private lemma caseA_contains_two_cell {X : Type} [TopologicalSpace X] [T2Space X]
    (C : Set X) [CWComplex C] (hsub2 : Subsingleton (cell C 2))
    (hskel2 : (skeleton C 2 : Set X) = C)
    (hasph : ∀ n ≥ 2, ∀ x : C, Subsingleton (π_ n C x))
    (E : Subcomplex C) (hconn : IsConnected (E : Set X))
    (h2in : ∃ j₂ : cell C 2, j₂ ∈ E.I 2) :
    ∀ n ≥ 2, ∀ x : (E : Set X), Subsingleton (π_ n (E : Set X) x) := by
  classical
  have hall2 : ∀ j : cell C 2, j ∈ E.I 2 := by
    obtain ⟨j₂, hj₂⟩ := h2in
    intro j
    rw [Subsingleton.elim j j₂]
    exact hj₂
  have hemp_ge3 : ∀ k ≥ 3, IsEmpty (cell C k) :=
    fun k hk => isEmpty_cell_of_skeleton_eq (d := 2) hskel2 (by omega)
  have hEpath : IsPathConnected (E : Set X) := isPathConnected_of_isConnected_cw hconn
  obtain ⟨x₀val, hx₀E⟩ := hconn.nonempty
  let x₀ : (E : Set X) := ⟨x₀val, hx₀E⟩
  let rPt : X → (E : Set X) := fun z => if hz : z ∈ (E : Set X) then ⟨z, hz⟩ else x₀
  -- For each 1-cell `e : cell C 1`, pick a path in `E` between `rPt (map 1 e (-1))` and `rPt (map 1 e 1)`
  have hpath_ex : ∀ e : cell C 1,
      ∃ γ : Path (rPt (map (C := C) 1 e (fun _ => -1))) (rPt (map (C := C) 1 e (fun _ => 1))), True := by
    intro e
    obtain ⟨γ, hγ⟩ := hEpath.joinedIn (rPt (map (C := C) 1 e (fun _ => -1))).1
      (rPt (map (C := C) 1 e (fun _ => -1))).2
      (rPt (map (C := C) 1 e (fun _ => 1))).1
      (rPt (map (C := C) 1 e (fun _ => 1))).2
    exact ⟨{
      toFun := fun t => ⟨γ t, hγ t⟩
      continuous_toFun := Continuous.subtype_mk γ.continuous _
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target
    }, trivial⟩
  choose γE _ using hpath_ex
  -- Helper: clamping `(u + 1) / 2` into `I`
  let toI : ℝ → I := fun u =>
    ⟨max 0 (min 1 ((u + 1) / 2)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have htoI_cont : Continuous toI :=
    Continuous.subtype_mk (continuous_const.max (continuous_const.min ((continuous_id.add continuous_const).div_const 2))) _
  have htoI_neg1 : toI (-1) = 0 := Subtype.ext (by simp [toI])
  have htoI_pos1 : toI 1 = 1 := Subtype.ext (by simp [toI])
  -- Retraction `r : C → E`
  let r : C → (E : Set X) := fun z =>
    if hzE : z.1 ∈ (E : Set X) then ⟨z.1, hzE⟩
    else if h1 : ∃ e : cell C 1, z.1 ∈ openCell (C := C) 1 e then
      let e := Classical.choose h1
      γE e (toI (((map (C := C) 1 e).symm z.1) 0))
    else x₀
  have hr_eq_id : ∀ y : (E : Set X), r ⟨y.1, E.subset_complex y.2⟩ = y := fun y => by
    simp only [r, dif_pos y.2]
  have hr_cont : Continuous r := by
    refine continuous_of_continuous_on_closedCell r fun k j => ?_
    match k with
    | 0 =>
      -- `closedBall (0 : Fin 0 → ℝ) 1` is a Subsingleton, so any map on it is continuous!
      haveI : Subsingleton (Metric.closedBall (0 : Fin 0 → ℝ) 1) :=
        ⟨fun a b => Subtype.ext (Subsingleton.elim a.1 b.1)⟩
      exact continuous_of_discreteTopology
    | 1 =>
      by_cases hjE : j ∈ E.I 1
      · have heq : (fun u : Metric.closedBall (0 : Fin 1 → ℝ) 1 =>
            r ⟨map (C := C) 1 j u.1, closedCell_subset_complex 1 j ⟨u.1, u.2, rfl⟩⟩) =
            fun u => ⟨map (C := C) 1 j u.1, E.closedCell_subset_of_mem hjE ⟨u.1, u.2, rfl⟩⟩ := by
          ext1 u
          simp only [r, dif_pos (E.closedCell_subset_of_mem hjE ⟨u.1, u.2, rfl⟩)]
        rw [heq]
        exact Continuous.subtype_mk ((continuousOn (C := C) 1 j).comp_continuous continuous_subtype_val fun u => u.2) _
      · have heq : (fun u : Metric.closedBall (0 : Fin 1 → ℝ) 1 =>
            r ⟨map (C := C) 1 j u.1, closedCell_subset_complex 1 j ⟨u.1, u.2, rfl⟩⟩) =
            fun u => γE j (toI (u.1 0)) := by
          ext1 u
          have hu_le : |u.1 0| ≤ 1 := by
            have hmem := Metric.mem_closedBall.mp u.2
            rw [dist_zero_right] at hmem
            have h0 : ‖u.1 0‖ ≤ 1 := (norm_le_pi_norm u.1 0).trans hmem
            simpa [Real.norm_eq_abs] using h0
          by_cases hlt : |u.1 0| < 1
          · have huball : u.1 ∈ Metric.ball (0 : Fin 1 → ℝ) 1 := by
              rw [Metric.mem_ball, dist_zero_right]
              exact (pi_norm_lt_iff zero_lt_one).mpr fun i => by
                rw [Subsingleton.elim i (0 : Fin 1)]; simpa [Real.norm_eq_abs] using hlt
            have hopen : map (C := C) 1 j u.1 ∈ openCell (C := C) 1 j := ⟨u.1, huball, rfl⟩
            have hnotE : map (C := C) 1 j u.1 ∉ (E : Set X) :=
              Set.disjoint_left.mp (E.disjoint_openCell_subcomplex_of_not_mem hjE) hopen
            have hex1 : ∃ e : cell C 1, map (C := C) 1 j u.1 ∈ openCell (C := C) 1 e := ⟨j, hopen⟩
            have he_eq : Classical.choose hex1 = j := by
              by_contra hne
              exact Set.disjoint_left.mp (disjoint_openCell_of_ne (by simp [hne]))
                (Classical.choose_spec hex1) hopen
            have hsymm : (map (C := C) 1 j).symm (map (C := C) 1 j u.1) = u.1 :=
              (map (C := C) 1 j).left_inv (by rw [source_eq]; exact huball)
            dsimp only [r]
            rw [dif_neg hnotE, dif_pos hex1]
            generalize hch : Classical.choose hex1 = e at he_eq ⊢
            subst he_eq
            rw [hsymm]
          · have habs1 : |u.1 0| = 1 := le_antisymm hu_le (le_of_not_gt hlt)
            have husph : u.1 ∈ Metric.sphere (0 : Fin 1 → ℝ) 1 := by
              rw [Metric.mem_sphere, dist_zero_right, Pi.norm_def]
              have hsup : Finset.univ.sup (fun i : Fin 1 => ‖u.1 i‖₊) = ‖u.1 0‖₊ := by
                simp [Finset.univ_unique, Fin.default_eq_zero]
              rw [hsup]; simpa [Real.norm_eq_abs] using habs1
            have hfr : map (C := C) 1 j u.1 ∈ cellFrontier (C := C) 1 j := ⟨u.1, husph, rfl⟩
            have hsk0 : map (C := C) 1 j u.1 ∈ (skeleton C 0 : Set X) :=
              cellFrontier_subset_skeleton 0 j hfr
            have hno1 : ¬ ∃ e : cell C 1, map (C := C) 1 j u.1 ∈ openCell (C := C) 1 e := by
              rintro ⟨e, he⟩
              exact Set.disjoint_left.mp (disjoint_skeleton_openCell (show (0 : ℕ∞) < (1 : ℕ) by norm_num)) hsk0 he
            have hr_eq_rPt : r ⟨map (C := C) 1 j u.1, closedCell_subset_complex 1 j ⟨u.1, u.2, rfl⟩⟩ =
                rPt (map (C := C) 1 j u.1) := by
              dsimp only [r, rPt]
              by_cases hzE : map (C := C) 1 j u.1 ∈ (E : Set X)
              · rw [dif_pos hzE, dif_pos hzE]
              · rw [dif_neg hzE, dif_neg hno1, dif_neg hzE]
            rw [hr_eq_rPt]
            rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs1 with hpos | hneg
            · have hu1 : u.1 = fun _ => 1 := by ext i; fin_cases i; exact hpos
              rw [hpos, htoI_pos1, hu1, (γE j).target]
            · have hu1 : u.1 = fun _ => -1 := by ext i; fin_cases i; exact hneg
              rw [hneg, htoI_neg1, hu1, (γE j).source]
        rw [heq]
        exact (γE j).continuous.comp (htoI_cont.comp ((continuous_apply (0 : Fin 1)).comp continuous_subtype_val))
    | 2 =>
      have hjE : j ∈ E.I 2 := hall2 j
      have heq : (fun u : Metric.closedBall (0 : Fin 2 → ℝ) 1 =>
          r ⟨map (C := C) 2 j u.1, closedCell_subset_complex 2 j ⟨u.1, u.2, rfl⟩⟩) =
          fun u => ⟨map (C := C) 2 j u.1, E.closedCell_subset_of_mem hjE ⟨u.1, u.2, rfl⟩⟩ := by
        ext1 u
        simp only [r, dif_pos (E.closedCell_subset_of_mem hjE ⟨u.1, u.2, rfl⟩)]
      rw [heq]
      exact Continuous.subtype_mk ((continuousOn (C := C) 2 j).comp_continuous continuous_subtype_val fun u => u.2) _
    | k + 3 =>
      exact (hemp_ge3 (k + 3) (by omega)).elim j
  intro n hn x
  let incl : C((E : Set X), C) :=
    ⟨fun y => ⟨y.1, E.subset_complex y.2⟩, Continuous.subtype_mk continuous_subtype_val _⟩
  exact subsingleton_pi_of_retract incl ⟨r, hr_cont⟩ hr_eq_id (hasph n hn (incl x))

/- ### Part 4: Finite 1-Dimensional Subcomplex Extraction -/

private lemma finite_openCells_meeting_compact {X : Type*} [TopologicalSpace X] [T2Space X]
    {E : Set X} [CWComplex E] {K : Set X} (hKE : K ⊆ E) (hKc : IsCompact K) (d : ℕ) :
    {j : cell E d | (openCell (C := E) d j ∩ K).Nonempty}.Finite := by
  classical
  let S : Set (cell E d) := {j : cell E d | (openCell (C := E) d j ∩ K).Nonempty}
  have hex : ∀ j : S, ∃ z ∈ openCell (C := E) d j.1, z ∈ K := fun j => j.2
  choose p hp_open hp_K using hex
  have hp_inj : Function.Injective p := by
    intro j₁ j₂ h
    by_contra hne
    have hval_ne : j₁.1 ≠ j₂.1 := fun heq => hne (Subtype.ext heq)
    have hdisj : Disjoint (openCell (C := E) d j₁.1) (openCell (C := E) d j₂.1) :=
      disjoint_openCell_of_ne (by simp [hval_ne])
    exact Set.disjoint_left.mp hdisj (hp_open j₁) (h ▸ hp_open j₂)
  have hsub_closed : ∀ B : Set X, B ⊆ Set.range p → IsClosed B := by
    intro B hBp
    have hBE : B ⊆ E := hBp.trans (by rintro _ ⟨j, rfl⟩; exact hKE (hp_K j))
    refine (CWComplex.closed E B hBE).mpr fun k i => ?_
    have hpre_fin : {j : S | p j ∈ closedCell (C := E) k i}.Finite := by
      obtain ⟨J, hJ⟩ := CWComplex.cellFrontier_subset_finite_openCell (C := E) k i
      have hval_fin : (Subtype.val '' {j : S | p j ∈ closedCell (C := E) k i}).Finite := by
        by_cases hdk : d = k
        · subst hdk
          refine (Set.finite_singleton i).subset ?_
          rintro _ ⟨j, hj, rfl⟩
          rw [← cellFrontier_union_openCell_eq_closedCell] at hj
          rcases hj with hfr | hop
          · exfalso
            have hfr' := hJ hfr
            simp only [Set.mem_iUnion, Finset.mem_coe] at hfr'
            obtain ⟨m, hmd, j', _, hmem⟩ := hfr'
            exact Set.disjoint_left.mp (disjoint_openCell_of_ne (by simp [Nat.ne_of_gt hmd])) (hp_open j) hmem
          · by_contra hne
            have hne' : j.1 ≠ i := hne
            exact Set.disjoint_left.mp (disjoint_openCell_of_ne (by simp [hne'])) (hp_open j) hop
        · by_cases hlt : d < k
          · refine (J d).finite_toSet.subset ?_
            rintro _ ⟨j, hj, rfl⟩
            rw [← cellFrontier_union_openCell_eq_closedCell] at hj
            rcases hj with hfr | hop
            · have hfr' := hJ hfr
              simp only [Set.mem_iUnion, Finset.mem_coe] at hfr'
              obtain ⟨m, _, j', hj'J, hmem⟩ := hfr'
              by_cases hmd : m = d
              · subst hmd
                by_cases hjj' : j.1 = j'
                · rwa [hjj']
                · exfalso
                  exact Set.disjoint_left.mp (disjoint_openCell_of_ne (by simp [hjj'])) (hp_open j) hmem
              · exfalso
                exact Set.disjoint_left.mp (disjoint_openCell_of_ne (by simp [Ne.symm hmd])) (hp_open j) hmem
            · exfalso
              exact Set.disjoint_left.mp (disjoint_openCell_of_ne (by simp [hdk])) (hp_open j) hop
          · refine Set.finite_empty.subset ?_
            rintro _ ⟨j, hj, rfl⟩
            rw [← cellFrontier_union_openCell_eq_closedCell] at hj
            rcases hj with hfr | hop
            · have hfr' := hJ hfr
              simp only [Set.mem_iUnion, Finset.mem_coe] at hfr'
              obtain ⟨m, hmk, j', _, hmem⟩ := hfr'
              exact Set.disjoint_left.mp (disjoint_openCell_of_ne (by simp [show d ≠ m by omega])) (hp_open j) hmem
            · exact Set.disjoint_left.mp (disjoint_openCell_of_ne (by simp [hdk])) (hp_open j) hop
      exact hval_fin.of_finite_image Subtype.val_injective.injOn
    have hfin_inter : (B ∩ closedCell (C := E) k i).Finite := by
      refine (hpre_fin.image p).subset ?_
      rintro z ⟨hzB, hzcl⟩
      obtain ⟨j, rfl⟩ := hBp hzB
      exact ⟨j, hzcl, rfl⟩
    exact hfin_inter.isClosed
  have hrp_sub_K : Set.range p ⊆ K := by rintro _ ⟨j, rfl⟩; exact hp_K j
  have hrp_compact : IsCompact (Set.range p) :=
    hKc.of_isClosed_subset (hsub_closed (Set.range p) Set.Subset.rfl) hrp_sub_K
  -- Cover `Set.range p` by open sets `(Set.range p \ {z})ᶜ` — each meets `Set.range p` in `{z}`!
  have hrp_fin : (Set.range p).Finite := by
    obtain ⟨t, ht⟩ := hrp_compact.elim_finite_subcover
      (fun z : Set.range p => (Set.range p \ {z.1})ᶜ)
      (fun z => (hsub_closed (Set.range p \ {z.1}) Set.sdiff_subset).isOpen_compl)
      (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, by simp⟩)
    refine (t.image Subtype.val).finite_toSet.subset ?_
    intro x hx
    have hx' := ht hx
    simp only [Finset.mem_coe, Set.mem_iUnion, Set.mem_compl_iff, Set.mem_diff,
      Set.mem_singleton_iff, not_and, not_not] at hx' ⊢
    obtain ⟨z, hzt, hxz⟩ := hx'
    exact Finset.mem_image.mpr ⟨z, hzt, (hxz hx).symm⟩
  haveI : _root_.Finite (Set.range p) := hrp_fin.to_subtype
  haveI : _root_.Finite S := Finite.of_injective (fun j => (⟨p j, ⟨j, rfl⟩⟩ : Set.range p))
    (fun j₁ j₂ h => hp_inj (congrArg Subtype.val h))
  exact Set.toFinite S

private lemma exists_finite_subcomplex_oneDim {X : Type*} [TopologicalSpace X] [T2Space X]
    {E : Set X} [CWComplex E] (hno2 : ∀ k ≥ 2, IsEmpty (cell E k))
    {K : Set X} (hKE : K ⊆ E) (hKc : IsCompact K) (hKconn : IsConnected K) :
    ∃ G : Subcomplex E, K ⊆ (G : Set X) ∧ IsConnected (G : Set X) ∧
      _root_.Finite (cell (G : Set X) 0) ∧ _root_.Finite (cell (G : Set X) 1) ∧
      ∀ k ≥ 2, IsEmpty (cell (G : Set X) k) := by
  classical
  let S₁ : Set (cell E 1) := {e : cell E 1 | (openCell (C := E) 1 e ∩ K).Nonempty}
  have hS₁_fin : S₁.Finite := finite_openCells_meeting_compact hKE hKc 1
  let S₀_direct : Set (cell E 0) := {v : cell E 0 | (openCell (C := E) 0 v ∩ K).Nonempty}
  have hS₀d_fin : S₀_direct.Finite := finite_openCells_meeting_compact hKE hKc 0
  let S₀_bd : Set (cell E 0) :=
    ⋃ e ∈ S₁, {v : cell E 0 | closedCell (C := E) 0 v ⊆ cellFrontier (C := E) 1 e}
  have hS₀b_fin : S₀_bd.Finite := by
    refine hS₁_fin.biUnion fun e _ => ?_
    obtain ⟨u, v, huv⟩ := CWComplex.exists_cellFrontier_one_eq (C := E) e
    refine ((Set.finite_singleton u).union (Set.finite_singleton v)).subset fun w hw => ?_
    have hw_mem : map (C := E) 0 w ![] ∈ cellFrontier (C := E) 1 e :=
      hw (by rw [closedCell_zero_eq_singleton]; rfl)
    rw [huv, closedCell_zero_eq_singleton, closedCell_zero_eq_singleton] at hw_mem
    rcases hw_mem with hwu | hwv
    · exact Or.inl (RelCWComplex.injective_map_zero E hwu)
    · exact Or.inr (RelCWComplex.injective_map_zero E hwv)
  let S₀ : Set (cell E 0) := S₀_direct ∪ S₀_bd
  have hS₀_fin : S₀.Finite := hS₀d_fin.union hS₀b_fin
  let carrierG : Set X :=
    (⋃ v ∈ S₀, closedCell (C := E) 0 v) ∪ (⋃ e ∈ S₁, closedCell (C := E) 1 e)
  have hG_closed : IsClosed carrierG :=
    (hS₀_fin.isClosed_biUnion fun _ _ => isClosed_closedCell).union
      (hS₁_fin.isClosed_biUnion fun _ _ => isClosed_closedCell)
  let IG : (k : ℕ) → Set (cell E k) := fun k =>
    match k with
    | 0 => S₀
    | 1 => S₁
    | _ + 2 => ∅
  have hG_union : ∅ ∪ ⋃ (k : ℕ) (j : IG k), openCell (C := E) k j.1 = carrierG := by
    rw [Set.empty_union]
    ext z
    constructor
    · simp only [Set.mem_iUnion, Subtype.exists]
      rintro ⟨k, j, hj, hzj⟩
      cases k with
      | zero => exact Or.inl (Set.mem_biUnion hj (openCell_subset_closedCell 0 j hzj))
      | succ k =>
        cases k with
        | zero => exact Or.inr (Set.mem_biUnion hj (openCell_subset_closedCell 1 j hzj))
        | succ _ => exact hj.elim
    · rintro (hz0 | hz1)
      · obtain ⟨v, hv, hzv⟩ := Set.mem_iUnion₂.mp hz0
        rw [closedCell_zero_eq_singleton] at hzv
        refine Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr ⟨⟨v, hv⟩, ?_⟩⟩
        rw [openCell_zero_eq_singleton]; exact hzv
      · obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.mp hz1
        rw [← cellFrontier_union_openCell_eq_closedCell] at hze
        rcases hze with hfr | hop
        · obtain ⟨u, v, huv⟩ := CWComplex.exists_cellFrontier_one_eq (C := E) e
          rw [huv] at hfr
          rcases hfr with hzu | hzv
          · have hu_in : u ∈ S₀ := Or.inr (Set.mem_biUnion he (by rw [huv]; exact Set.subset_union_left))
            refine Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr ⟨⟨u, hu_in⟩, ?_⟩⟩
            rw [openCell_zero_eq_singleton]; rwa [closedCell_zero_eq_singleton] at hzu
          · have hv_in : v ∈ S₀ := Or.inr (Set.mem_biUnion he (by rw [huv]; exact Set.subset_union_right))
            refine Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr ⟨⟨v, hv_in⟩, ?_⟩⟩
            rw [openCell_zero_eq_singleton]; rwa [closedCell_zero_eq_singleton] at hzv
        · exact Set.mem_iUnion.mpr ⟨1, Set.mem_iUnion.mpr ⟨⟨e, he⟩, hop⟩⟩
  let G : Subcomplex E := Subcomplex.mk carrierG IG hG_closed hG_union
  have hKG : K ⊆ (G : Set X) := by
    intro z hzK
    have hzE : z ∈ E := hKE hzK
    have hz_open : ∃ k : ℕ, ∃ j : cell E k, z ∈ openCell (C := E) k j := by
      have hu := CWComplex.iUnion_openCell_eq_complex (C := E)
      rw [← hu] at hzE
      simpa [Set.mem_iUnion] using hzE
    obtain ⟨k, j, hzj'⟩ := hz_open
    match k, j, hzj' with
    | 0, j, hzj' =>
      have hj0 : j ∈ S₀ := Or.inl ⟨z, hzj', hzK⟩
      exact Or.inl (Set.mem_biUnion hj0 (openCell_subset_closedCell 0 j hzj'))
    | 1, j, hzj' =>
      have hj1 : j ∈ S₁ := ⟨z, hzj', hzK⟩
      exact Or.inr (Set.mem_biUnion hj1 (openCell_subset_closedCell 1 j hzj'))
    | m + 2, j, _ =>
      exact (hno2 (m + 2) (by omega)).elim j
  have hGconn : IsConnected (G : Set X) := by
    refine ⟨hKconn.nonempty.mono hKG, ?_⟩
    -- Every `z ∈ G` lies in a connected subset `A_z ⊆ G` meeting `K`!
    have hGeq : (G : Set X) = K ∪ (⋃ v ∈ S₀_direct, closedCell (C := E) 0 v) ∪
        (⋃ e ∈ S₁, closedCell (C := E) 1 e) := by
      ext z; constructor
      · rintro (hz0 | hz1)
        · obtain ⟨v, hv, hzv⟩ := Set.mem_iUnion₂.mp hz0
          rcases hv with hvd | hvb
          · exact Or.inl (Or.inr (Set.mem_biUnion hvd hzv))
          · obtain ⟨e, he, hsub⟩ := Set.mem_iUnion₂.mp hvb
            exact Or.inr (Set.mem_biUnion he ((hsub.trans (cellFrontier_subset_closedCell 1 e)) hzv))
        · exact Or.inr hz1
      · rintro ((hzK | hz0) | hz1)
        · exact hKG hzK
        · obtain ⟨v, hv, hzv⟩ := Set.mem_iUnion₂.mp hz0
          exact Or.inl (Set.mem_biUnion (Or.inl hv) hzv)
        · exact Or.inr hz1
    rw [hGeq]
    obtain ⟨z₀, hz₀K⟩ := hKconn.nonempty
    let fam : Set (Set X) :=
      {A : Set X | ∃ B : Set X,
        (B = K ∨ (∃ v ∈ S₀_direct, B = closedCell (C := E) 0 v) ∨ (∃ e ∈ S₁, B = closedCell (C := E) 1 e)) ∧
        A = K ∪ B}
    have hfam_eq : ⋃₀ fam = K ∪ (⋃ v ∈ S₀_direct, closedCell (C := E) 0 v) ∪
        (⋃ e ∈ S₁, closedCell (C := E) 1 e) := by
      ext z; constructor
      · rintro ⟨A, ⟨B, hB, rfl⟩, hzK | hzB⟩
        · exact Or.inl (Or.inl hzK)
        · rcases hB with rfl | ⟨v, hv, rfl⟩ | ⟨e, he, rfl⟩
          · exact Or.inl (Or.inl hzB)
          · exact Or.inl (Or.inr (Set.mem_biUnion hv hzB))
          · exact Or.inr (Set.mem_biUnion he hzB)
      · rintro ((hzK | hz0) | hz1)
        · exact ⟨K ∪ K, ⟨K, Or.inl rfl, rfl⟩, Or.inl hzK⟩
        · obtain ⟨v, hv, hzv⟩ := Set.mem_iUnion₂.mp hz0
          exact ⟨K ∪ closedCell (C := E) 0 v, ⟨closedCell (C := E) 0 v, Or.inr (Or.inl ⟨v, hv, rfl⟩), rfl⟩, Or.inr hzv⟩
        · obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.mp hz1
          exact ⟨K ∪ closedCell (C := E) 1 e, ⟨closedCell (C := E) 1 e, Or.inr (Or.inr ⟨e, he, rfl⟩), rfl⟩, Or.inr hze⟩
    rw [← hfam_eq]
    refine isPreconnected_sUnion z₀ fam (fun A hA => ?_) (fun A hA => ?_)
    · rcases hA with ⟨B, _, rfl⟩; exact Or.inl hz₀K
    · rcases hA with ⟨B, hB, rfl⟩
      rcases hB with rfl | ⟨v, hv, rfl⟩ | ⟨e, he, rfl⟩
      · rw [Set.union_self]; exact hKconn.isPreconnected
      · obtain ⟨w, hwop, hwK⟩ := hv
        exact hKconn.isPreconnected.union w hwK (openCell_subset_closedCell 0 v hwop)
          (isPathConnected_closedCell 0 v).isConnected.isPreconnected
      · obtain ⟨w, hwop, hwK⟩ := he
        exact hKconn.isPreconnected.union w hwK (openCell_subset_closedCell 1 e hwop)
          (isPathConnected_closedCell 1 e).isConnected.isPreconnected
  refine ⟨G, hKG, hGconn, hS₀_fin.to_subtype, hS₁_fin.to_subtype, fun k hk => ?_⟩
  match k with
  | m + 2 => exact ⟨fun j => j.2⟩

/- ### Part 5: Universal Covering Tree of a Finite Connected 1-Dimensional CW Complex -/

section TreeCover

open scoped Classical

variable {X : Type*} [TopologicalSpace X] [T2Space X]
variable (G : Set X) [CWComplex G]

/- Endpoints of each 1-cell of `G`. -/
private noncomputable def edgeSrc (e : cell G 1) : cell G 0 :=
  Classical.choose (by
    obtain ⟨u, v, huv⟩ := CWComplex.exists_cellFrontier_one_eq (C := G) e
    have hm : map (C := G) 1 e (fun _ => -1) ∈ cellFrontier (C := G) 1 e := by
      rw [RelCWComplex.cellFrontier_one_eq]
      exact ⟨fun _ => -1, Or.inl (by ext i; fin_cases i; simp), rfl⟩
    rw [huv, closedCell_zero_eq_singleton, closedCell_zero_eq_singleton] at hm
    rcases hm with h | h
    · exact ⟨u, h.symm⟩
    · exact ⟨v, h.symm⟩ : ∃ v : cell G 0, map (C := G) 0 v ![] = map (C := G) 1 e (fun _ => -1))

private noncomputable def edgeTgt (e : cell G 1) : cell G 0 :=
  Classical.choose (by
    obtain ⟨u, v, huv⟩ := CWComplex.exists_cellFrontier_one_eq (C := G) e
    have hm : map (C := G) 1 e (fun _ => 1) ∈ cellFrontier (C := G) 1 e := by
      rw [RelCWComplex.cellFrontier_one_eq]
      exact ⟨fun _ => 1, Or.inr (by ext i; fin_cases i; simp), rfl⟩
    rw [huv, closedCell_zero_eq_singleton, closedCell_zero_eq_singleton] at hm
    rcases hm with h | h
    · exact ⟨u, h.symm⟩
    · exact ⟨v, h.symm⟩ : ∃ v : cell G 0, map (C := G) 0 v ![] = map (C := G) 1 e (fun _ => 1))

private lemma map_edgeSrc (e : cell G 1) :
    map (C := G) 0 (edgeSrc G e) ![] = map (C := G) 1 e (fun _ => -1) :=
  Classical.choose_spec (by
    obtain ⟨u, v, huv⟩ := CWComplex.exists_cellFrontier_one_eq (C := G) e
    have hm : map (C := G) 1 e (fun _ => -1) ∈ cellFrontier (C := G) 1 e := by
      rw [RelCWComplex.cellFrontier_one_eq]
      exact ⟨fun _ => -1, Or.inl (by ext i; fin_cases i; simp), rfl⟩
    rw [huv, closedCell_zero_eq_singleton, closedCell_zero_eq_singleton] at hm
    rcases hm with h | h
    · exact ⟨u, h.symm⟩
    · exact ⟨v, h.symm⟩ : ∃ v : cell G 0, map (C := G) 0 v ![] = map (C := G) 1 e (fun _ => -1))

private lemma map_edgeTgt (e : cell G 1) :
    map (C := G) 0 (edgeTgt G e) ![] = map (C := G) 1 e (fun _ => 1) :=
  Classical.choose_spec (by
    obtain ⟨u, v, huv⟩ := CWComplex.exists_cellFrontier_one_eq (C := G) e
    have hm : map (C := G) 1 e (fun _ => 1) ∈ cellFrontier (C := G) 1 e := by
      rw [RelCWComplex.cellFrontier_one_eq]
      exact ⟨fun _ => 1, Or.inr (by ext i; fin_cases i; simp), rfl⟩
    rw [huv, closedCell_zero_eq_singleton, closedCell_zero_eq_singleton] at hm
    rcases hm with h | h
    · exact ⟨u, h.symm⟩
    · exact ⟨v, h.symm⟩ : ∃ v : cell G 0, map (C := G) 0 v ![] = map (C := G) 1 e (fun _ => 1))

private abbrev DEd (G : Set X) [CWComplex G] := cell G 1 × Bool

private noncomputable def dsrc (d : DEd G) : cell G 0 :=
  if d.2 then edgeTgt G d.1 else edgeSrc G d.1

private noncomputable def dtgt (d : DEd G) : cell G 0 :=
  if d.2 then edgeSrc G d.1 else edgeTgt G d.1

private def drev {G : Set X} [CWComplex G] (d : DEd G) : DEd G := (d.1, !d.2)

private lemma drev_drev {G : Set X} [CWComplex G] (d : DEd G) : drev (drev d) = d := by
  cases d with | mk e b => cases b <;> rfl

private lemma dsrc_drev (d : DEd G) : dsrc G (drev d) = dtgt G d := by
  cases d with | mk e b => cases b <;> rfl

private lemma dtgt_drev (d : DEd G) : dtgt G (drev d) = dsrc G d := by
  cases d with | mk e b => cases b <;> rfl

private def dcoord (b : Bool) (t : ℝ) : ℝ :=
  if b then 1 - 2 * t else 2 * t - 1

private noncomputable def dmap (d : DEd G) (t : ℝ) : X :=
  map (C := G) 1 d.1 (fun _ => dcoord d.2 t)

private lemma dmap_zero (d : DEd G) : dmap G d 0 = map (C := G) 0 (dsrc G d) ![] := by
  cases d with
  | mk e b =>
    cases b <;> simp [dmap, dcoord, dsrc, map_edgeSrc, map_edgeTgt]

private lemma dmap_one (d : DEd G) : dmap G d 1 = map (C := G) 0 (dtgt G d) ![] := by
  cases d with
  | mk e b =>
    cases b <;> simp only [dmap, dcoord, dtgt, Bool.false_eq_true, ↓reduceIte, mul_one]
    · have : (2 : ℝ) - 1 = 1 := by norm_num
      simp only [this]; exact (map_edgeTgt G e).symm
    · have : (1 : ℝ) - 2 = -1 := by norm_num
      simp only [this]; exact (map_edgeSrc G e).symm

private lemma dcoord_mem_Ioo {b : Bool} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    |dcoord b t| < 1 := by
  cases b <;> simp only [dcoord, Bool.false_eq_true, ↓reduceIte, abs_lt] <;> constructor <;> linarith

private lemma dcoord_mem_Icc {b : Bool} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |dcoord b t| ≤ 1 := by
  cases b <;> simp only [dcoord, Bool.false_eq_true, ↓reduceIte, abs_le] <;> constructor <;> linarith

private lemma dmap_mem_openCell {d : DEd G} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    dmap G d t ∈ openCell (C := G) 1 d.1 := by
  refine ⟨fun _ => dcoord d.2 t, ?_, rfl⟩
  rw [Metric.mem_ball, dist_zero_right, Pi.norm_def]
  have hsup : Finset.univ.sup (fun _ : Fin 1 => ‖dcoord d.2 t‖₊) = ‖dcoord d.2 t‖₊ := by
    simp [Finset.univ_unique, Fin.default_eq_zero]
  rw [hsup]
  simpa [Real.norm_eq_abs] using dcoord_mem_Ioo ht0 ht1

private lemma dmap_mem_closedCell {d : DEd G} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    dmap G d t ∈ closedCell (C := G) 1 d.1 := by
  refine ⟨fun _ => dcoord d.2 t, ?_, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, Pi.norm_def]
  have hsup : Finset.univ.sup (fun _ : Fin 1 => ‖dcoord d.2 t‖₊) = ‖dcoord d.2 t‖₊ := by
    simp [Finset.univ_unique, Fin.default_eq_zero]
  rw [hsup]
  simpa [Real.norm_eq_abs] using dcoord_mem_Icc ht0 ht1

/- Reduced walks stored in reverse order (head = most recent step) starting from `v₀`. -/
private noncomputable def endV (v₀ : cell G 0) : List (DEd G) → cell G 0
  | [] => v₀
  | d :: _ => dtgt G d

private inductive IsRedWalk (v₀ : cell G 0) : List (DEd G) → Prop
  | nil : IsRedWalk v₀ []
  | cons (d : DEd G) (w : List (DEd G)) (hw : IsRedWalk v₀ w)
      (hsrc : dsrc G d = endV G v₀ w) (hback : w.head? ≠ some (drev d)) :
      IsRedWalk v₀ (d :: w)

private lemma isRedWalk_tail {v₀ : cell G 0} {d : DEd G} {w : List (DEd G)}
    (hw : IsRedWalk G v₀ (d :: w)) : IsRedWalk G v₀ w := by
  cases hw with | cons _ _ hw' _ _ => exact hw'

private lemma isRedWalk_dsrc {v₀ : cell G 0} {d : DEd G} {w : List (DEd G)}
    (hw : IsRedWalk G v₀ (d :: w)) : dsrc G d = endV G v₀ w := by
  cases hw with | cons _ _ _ hsrc _ => exact hsrc

private lemma isRedWalk_hback {v₀ : cell G 0} {d : DEd G} {w : List (DEd G)}
    (hw : IsRedWalk G v₀ (d :: w)) : w.head? ≠ some (drev d) := by
  cases hw with | cons _ _ _ _ hback => exact hback

private lemma exists_redWalk_step {v₀ : cell G 0} {w : List (DEd G)}
    (hw : IsRedWalk G v₀ w) {d : DEd G} (hsrc : dsrc G d = endV G v₀ w) :
    ∃ w' : List (DEd G), IsRedWalk G v₀ w' ∧ endV G v₀ w' = dtgt G d := by
  by_cases hb : w.head? = some (drev d)
  · cases w with
    | nil => simp at hb
    | cons d' w' =>
      simp only [List.head?_cons, Option.some.injEq] at hb
      subst hb
      refine ⟨w', isRedWalk_tail G hw, ?_⟩
      have hs := isRedWalk_dsrc G hw
      rw [dsrc_drev] at hs
      exact hs.symm
  · exact ⟨d :: w, IsRedWalk.cons d w hw hsrc hb, rfl⟩

private lemma exists_redWalk_of_isConnected
    (hfin0 : _root_.Finite (cell G 0)) (hfin1 : _root_.Finite (cell G 1))
    (hno2 : ∀ k ≥ 2, IsEmpty (cell G k))
    (hconn : IsConnected G) (v₀ v : cell G 0) :
    ∃ w : List (DEd G), IsRedWalk G v₀ w ∧ endV G v₀ w = v := by
  classical
  haveI := hfin0; haveI := hfin1
  let R : Set (cell G 0) := {u : cell G 0 | ∃ w : List (DEd G), IsRedWalk G v₀ w ∧ endV G v₀ w = u}
  have hv₀R : v₀ ∈ R := ⟨[], IsRedWalk.nil, rfl⟩
  have hedge_iff : ∀ e : cell G 1, edgeSrc G e ∈ R ↔ edgeTgt G e ∈ R := fun e => by
    constructor
    · rintro ⟨w, hw, he⟩
      exact exists_redWalk_step G hw (d := (e, false)) (by simpa [dsrc] using he.symm)
    · rintro ⟨w, hw, he⟩
      exact exists_redWalk_step G hw (d := (e, true)) (by simpa [dsrc] using he.symm)
  let A : Set X := (⋃ u ∈ R, closedCell (C := G) 0 u) ∪ (⋃ e ∈ {e : cell G 1 | edgeSrc G e ∈ R}, closedCell (C := G) 1 e)
  let B : Set X := (⋃ u ∈ Rᶜ, closedCell (C := G) 0 u) ∪ (⋃ e ∈ {e : cell G 1 | edgeSrc G e ∉ R}, closedCell (C := G) 1 e)
  have hA_cl : IsClosed A :=
    ((Set.toFinite R).isClosed_biUnion fun _ _ => isClosed_closedCell).union
      ((Set.toFinite {e : cell G 1 | edgeSrc G e ∈ R}).isClosed_biUnion fun _ _ => isClosed_closedCell)
  have hB_cl : IsClosed B :=
    ((Set.toFinite Rᶜ).isClosed_biUnion fun _ _ => isClosed_closedCell).union
      ((Set.toFinite {e : cell G 1 | edgeSrc G e ∉ R}).isClosed_biUnion fun _ _ => isClosed_closedCell)
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro z hzA hzB
    have hcell_R : ∀ u : cell G 0, z = map (C := G) 0 u ![] → u ∈ R := by
      intro u hzu
      rcases hzA with h0 | h1
      · obtain ⟨u', hu'R, hzu'⟩ := Set.mem_iUnion₂.mp h0
        rw [closedCell_zero_eq_singleton] at hzu'
        have := RelCWComplex.injective_map_zero G (hzu.symm.trans hzu')
        rwa [this]
      · obtain ⟨e, heR, hze⟩ := Set.mem_iUnion₂.mp h1
        rw [← cellFrontier_union_openCell_eq_closedCell] at hze
        rcases hze with hfr | hop
        · rw [RelCWComplex.cellFrontier_one_eq] at hfr
          rcases hfr with ⟨t, ht, hmt⟩
          rcases ht with rfl | rfl
          · have h1 : map (C := G) 1 e (fun _ => -1) = map (C := G) 0 (edgeSrc G e) ![] := (map_edgeSrc G e).symm
            have heq : (fun _ : Fin 1 => (-1 : ℝ)) = -1 := rfl
            rw [← heq, h1] at hmt
            have := RelCWComplex.injective_map_zero G (hzu.symm.trans hmt.symm)
            rwa [this]
          · have h1 : map (C := G) 1 e (fun _ => 1) = map (C := G) 0 (edgeTgt G e) ![] := (map_edgeTgt G e).symm
            have heq : (fun _ : Fin 1 => (1 : ℝ)) = 1 := rfl
            rw [← heq, h1] at hmt
            have := RelCWComplex.injective_map_zero G (hzu.symm.trans hmt.symm)
            rw [this]; exact (hedge_iff e).mp heR
        · exfalso
          have hz0 : z ∈ openCell (C := G) 0 u := by rw [openCell_zero_eq_singleton]; exact hzu
          exact Set.disjoint_left.mp (disjoint_openCell_of_ne (by simp)) hz0 hop
    have hcell_notR : ∀ u : cell G 0, z = map (C := G) 0 u ![] → u ∉ R := by
      intro u hzu
      rcases hzB with h0 | h1
      · obtain ⟨u', hu'R, hzu'⟩ := Set.mem_iUnion₂.mp h0
        rw [closedCell_zero_eq_singleton] at hzu'
        have := RelCWComplex.injective_map_zero G (hzu.symm.trans hzu')
        rwa [this]
      · obtain ⟨e, heR, hze⟩ := Set.mem_iUnion₂.mp h1
        rw [← cellFrontier_union_openCell_eq_closedCell] at hze
        rcases hze with hfr | hop
        · rw [RelCWComplex.cellFrontier_one_eq] at hfr
          rcases hfr with ⟨t, ht, hmt⟩
          rcases ht with rfl | rfl
          · have h1 : map (C := G) 1 e (fun _ => -1) = map (C := G) 0 (edgeSrc G e) ![] := (map_edgeSrc G e).symm
            have heq : (fun _ : Fin 1 => (-1 : ℝ)) = -1 := rfl
            rw [← heq, h1] at hmt
            have := RelCWComplex.injective_map_zero G (hzu.symm.trans hmt.symm)
            rwa [this]
          · have h1 : map (C := G) 1 e (fun _ => 1) = map (C := G) 0 (edgeTgt G e) ![] := (map_edgeTgt G e).symm
            have heq : (fun _ : Fin 1 => (1 : ℝ)) = 1 := rfl
            rw [← heq, h1] at hmt
            have := RelCWComplex.injective_map_zero G (hzu.symm.trans hmt.symm)
            rw [this]; exact fun h => heR ((hedge_iff e).mpr h)
        · exfalso
          have hz0 : z ∈ openCell (C := G) 0 u := by rw [openCell_zero_eq_singleton]; exact hzu
          exact Set.disjoint_left.mp (disjoint_openCell_of_ne (by simp)) hz0 hop
    have hzG : z ∈ G := by
      rcases hzA with h0 | h1
      · obtain ⟨u, _, hzu⟩ := Set.mem_iUnion₂.mp h0; exact closedCell_subset_complex 0 u hzu
      · obtain ⟨e, _, hze⟩ := Set.mem_iUnion₂.mp h1; exact closedCell_subset_complex 1 e hze
    have hz_open : ∃ k : ℕ, ∃ j : cell G k, z ∈ openCell (C := G) k j := by
      rw [← CWComplex.iUnion_openCell_eq_complex (C := G)] at hzG
      simpa [Set.mem_iUnion] using hzG
    obtain ⟨k, j, hzj⟩ := hz_open
    match k with
    | 0 =>
      rw [openCell_zero_eq_singleton] at hzj
      exact hcell_notR j hzj (hcell_R j hzj)
    | 1 =>
      have hj_in_R : edgeSrc G j ∈ R := by
        rcases hzA with h0 | h1
        · obtain ⟨u, _, hzu⟩ := Set.mem_iUnion₂.mp h0
          exfalso; rw [closedCell_zero_eq_singleton, ← openCell_zero_eq_singleton] at hzu
          exact Set.disjoint_left.mp (disjoint_openCell_of_ne (by simp)) hzu hzj
        · obtain ⟨e, heR, hze⟩ := Set.mem_iUnion₂.mp h1
          rw [← cellFrontier_union_openCell_eq_closedCell] at hze
          rcases hze with hfr | hop
          · exfalso
            exact Set.disjoint_left.mp (disjoint_skeleton_openCell (show (0 : ℕ∞) < (1 : ℕ) by norm_num))
              (cellFrontier_subset_skeleton 0 e hfr) hzj
          · have hej : e = j := by
              by_contra hne
              exact Set.disjoint_left.mp (disjoint_openCell_of_ne (by simp [hne])) hop hzj
            rwa [← hej]
      have hj_not_R : edgeSrc G j ∉ R := by
        rcases hzB with h0 | h1
        · obtain ⟨u, _, hzu⟩ := Set.mem_iUnion₂.mp h0
          exfalso; rw [closedCell_zero_eq_singleton, ← openCell_zero_eq_singleton] at hzu
          exact Set.disjoint_left.mp (disjoint_openCell_of_ne (by simp)) hzu hzj
        · obtain ⟨e, heR, hze⟩ := Set.mem_iUnion₂.mp h1
          rw [← cellFrontier_union_openCell_eq_closedCell] at hze
          rcases hze with hfr | hop
          · exfalso
            exact Set.disjoint_left.mp (disjoint_skeleton_openCell (show (0 : ℕ∞) < (1 : ℕ) by norm_num))
              (cellFrontier_subset_skeleton 0 e hfr) hzj
          · have hej : e = j := by
              by_contra hne
              exact Set.disjoint_left.mp (disjoint_openCell_of_ne (by simp [hne])) hop hzj
            rwa [← hej]
      exact hj_not_R hj_in_R
    | m + 2 => exact (hno2 (m + 2) (by omega)).elim j
  have hGsub : G ⊆ A ∪ B := by
    intro z hzG
    rw [← CWComplex.union (C := G)] at hzG
    simp only [Set.mem_iUnion] at hzG
    obtain ⟨k, j, hzj⟩ := hzG
    match k with
    | 0 =>
      by_cases hj : j ∈ R
      · exact Or.inl (Or.inl (Set.mem_biUnion hj hzj))
      · exact Or.inr (Or.inl (Set.mem_biUnion hj hzj))
    | 1 =>
      by_cases hj : edgeSrc G j ∈ R
      · exact Or.inl (Or.inr (Set.mem_biUnion hj hzj))
      · exact Or.inr (Or.inr (Set.mem_biUnion hj hzj))
    | m + 2 => exact (hno2 (m + 2) (by omega)).elim j
  by_contra hvR
  have hneA : (G ∩ A).Nonempty := ⟨map (C := G) 0 v₀ ![],
    closedCell_subset_complex 0 v₀ (by rw [closedCell_zero_eq_singleton]; rfl),
    Or.inl (Set.mem_biUnion hv₀R (by rw [closedCell_zero_eq_singleton]; rfl))⟩
  have hneB : (G ∩ B).Nonempty := ⟨map (C := G) 0 v ![],
    closedCell_subset_complex 0 v (by rw [closedCell_zero_eq_singleton]; rfl),
    Or.inl (Set.mem_biUnion hvR (by rw [closedCell_zero_eq_singleton]; rfl))⟩
  obtain ⟨z, -, hzA, hzB⟩ :=
    isPreconnected_closed_iff.mp hconn.isPreconnected A B hA_cl hB_cl hGsub hneA hneB
  exact Set.disjoint_left.mp hdisj hzA hzB

/- Points of the universal covering tree `TreePt G v₀`. -/
private inductive TreePt (v₀ : cell G 0) : Type _
  | root : TreePt v₀
  | edge (d : DEd G) (w : List (DEd G)) (hw : IsRedWalk G v₀ (d :: w))
      (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) : TreePt v₀

private def treeVertex {v₀ : cell G 0} : (w : List (DEd G)) → IsRedWalk G v₀ w → TreePt G v₀
  | [], _ => TreePt.root
  | d :: w, hw => TreePt.edge d w hw 1 zero_lt_one le_rfl

/- Embedding `TreePt G v₀` into `List (DEd G) →₀ ℝ` with the `ℓ¹` metric! -/
private noncomputable def walkVec : List (DEd G) → (List (DEd G) →₀ ℝ)
  | [] => 0
  | d :: w => Finsupp.single (d :: w) 1 + walkVec w

private lemma walkVec_apply (w u : List (DEd G)) :
    walkVec G w u =
      if u ≠ [] ∧ u <:+ w then 1 else 0 := by
  induction w with
  | nil =>
    simp only [walkVec, Finsupp.coe_zero, Pi.zero_apply, List.suffix_nil]
    split_ifs with h
    · exact absurd h.2 h.1
    · rfl
  | cons d w ih =>
    simp only [walkVec, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, ih]
    by_cases hu : d :: w = u
    · subst hu
      have hnsuf : ¬ (d :: w <:+ w) := fun h => by
        have := h.length_le; simp at this
      simp [hnsuf]
    · have hiff : u <:+ d :: w ↔ u <:+ w := by
        rw [List.suffix_cons_iff]
        exact ⟨fun h => h.resolve_left (Ne.symm hu), Or.inr⟩
      simp [hu, hiff]

private noncomputable def embed {v₀ : cell G 0} : TreePt G v₀ → (List (DEd G) →₀ ℝ)
  | TreePt.root => 0
  | TreePt.edge d w _ t _ _ => Finsupp.single (d :: w) t + walkVec G w

private lemma embed_vertex {v₀ : cell G 0} (w : List (DEd G)) (hw : IsRedWalk G v₀ w) :
    embed G (treeVertex G w hw) = walkVec G w := by
  cases w with
  | nil => rfl
  | cons d w' => rfl

private lemma embed_nonneg {v₀ : cell G 0} (a : TreePt G v₀) (u : List (DEd G)) :
    0 ≤ embed G a u := by
  cases a with
  | root => simp [embed]
  | edge d w _ t ht0 _ =>
    simp only [embed, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, walkVec_apply]
    split_ifs <;> linarith

private lemma embed_edge_apply {v₀ : cell G 0} (d : DEd G) (w : List (DEd G))
    (hw : IsRedWalk G v₀ (d :: w)) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) (u : List (DEd G)) :
    embed G (TreePt.edge d w hw t ht0 ht1) u =
      if u = d :: w then t else if u ≠ [] ∧ u <:+ w then 1 else 0 := by
  simp only [embed, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, walkVec_apply]
  by_cases hu : d :: w = u
  · subst hu
    have hnsuf : ¬ (d :: w <:+ w) := fun h => by have := h.length_le; simp at this
    simp [hnsuf]
  · simp [hu, Ne.symm hu]

private lemma embed_injective {v₀ : cell G 0} : Function.Injective (embed G (v₀ := v₀)) := by
  intro a b hab
  cases a with
  | root =>
    cases b with
    | root => rfl
    | edge d w hw t ht0 ht1 =>
      have h0 := congrArg (fun f => f (d :: w)) hab
      rw [embed_edge_apply] at h0
      simp only [embed, Finsupp.coe_zero, Pi.zero_apply, ↓reduceIte] at h0
      linarith
  | edge d₁ w₁ hw₁ t₁ ht₁0 ht₁1 =>
    cases b with
    | root =>
      have h0 := congrArg (fun f => f (d₁ :: w₁)) hab
      rw [embed_edge_apply] at h0
      simp only [embed, Finsupp.coe_zero, Pi.zero_apply, ↓reduceIte] at h0
      linarith
    | edge d₂ w₂ hw₂ t₂ ht₂0 ht₂1 =>
      have h1 : d₁ :: w₁ <:+ d₂ :: w₂ := by
        have hval := congrArg (fun f => f (d₁ :: w₁)) hab
        rw [embed_edge_apply, embed_edge_apply] at hval
        simp only [↓reduceIte] at hval
        split_ifs at hval with h h2
        · exact h ▸ List.suffix_rfl
        · exact h2.2.trans (List.suffix_cons d₂ w₂)
        · linarith
      have h2 : d₂ :: w₂ <:+ d₁ :: w₁ := by
        have hval := congrArg (fun f => f (d₂ :: w₂)) hab
        rw [embed_edge_apply, embed_edge_apply] at hval
        simp only [↓reduceIte] at hval
        split_ifs at hval with h h2'
        · exact h.symm ▸ List.suffix_rfl
        · exact h2'.2.trans (List.suffix_cons d₁ w₁)
        · linarith
      have hlen : (d₁ :: w₁).length = (d₂ :: w₂).length :=
        le_antisymm h1.length_le h2.length_le
      have hlist : d₁ :: w₁ = d₂ :: w₂ := by
        obtain ⟨l, hl⟩ := h1
        have hl0 : l = [] := List.eq_nil_of_length_eq_zero (by
          have h3 := congrArg List.length hl
          simp only [List.length_append, List.length_cons] at h3 hlen
          omega)
        subst hl0; simpa using hl
      cases hlist
      have ht : t₁ = t₂ := by
        have hval := congrArg (fun f => f (d₁ :: w₁)) hab
        rw [embed_edge_apply, embed_edge_apply] at hval
        simpa using hval
      subst ht
      rfl

/- `ℓ¹` norm on `List (DEd G) →₀ ℝ` and `MetricSpace (TreePt G v₀)`. -/
private noncomputable def l1Norm {α : Type*} (f : α →₀ ℝ) : ℝ :=
  f.sum fun _ r => |r|

private lemma l1Norm_eq_sum {α : Type*} [DecidableEq α] (f : α →₀ ℝ) {s : Finset α}
    (hs : f.support ⊆ s) : l1Norm f = ∑ u ∈ s, |f u| := by
  unfold l1Norm Finsupp.sum
  refine Finset.sum_subset hs fun u _ hu => ?_
  simp [Finsupp.notMem_support_iff.mp hu]

private lemma l1Norm_nonneg {α : Type*} (f : α →₀ ℝ) : 0 ≤ l1Norm f :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma l1Norm_zero {α : Type*} : l1Norm (0 : α →₀ ℝ) = 0 := by
  simp [l1Norm]

private lemma l1Norm_neg {α : Type*} (f : α →₀ ℝ) : l1Norm (-f) = l1Norm f := by
  classical
  rw [l1Norm_eq_sum (-f) (s := f.support) (by simp), l1Norm_eq_sum f Finset.Subset.rfl]
  refine Finset.sum_congr rfl fun u _ => by simp

private lemma l1Norm_add_le {α : Type*} (f g : α →₀ ℝ) :
    l1Norm (f + g) ≤ l1Norm f + l1Norm g := by
  classical
  let s := f.support ∪ g.support
  have hf : f.support ⊆ s := Finset.subset_union_left
  have hg : g.support ⊆ s := Finset.subset_union_right
  have hfg : (f + g).support ⊆ s := Finsupp.support_add
  rw [l1Norm_eq_sum (f + g) hfg, l1Norm_eq_sum f hf, l1Norm_eq_sum g hg, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  simpa using abs_add_le (f u) (g u)

private lemma abs_apply_le_l1Norm {α : Type*} (f : α →₀ ℝ) (u : α) :
    |f u| ≤ l1Norm f := by
  classical
  by_cases hu : u ∈ f.support
  · rw [l1Norm_eq_sum f Finset.Subset.rfl]
    exact Finset.single_le_sum (fun x _ => abs_nonneg (f x)) hu
  · rw [Finsupp.notMem_support_iff.mp hu, abs_zero]
    exact l1Norm_nonneg f

private lemma l1Norm_eq_zero_iff {α : Type*} (f : α →₀ ℝ) : l1Norm f = 0 ↔ f = 0 := by
  constructor
  · intro h
    ext u
    have hle := abs_apply_le_l1Norm f u
    rw [h] at hle
    exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
  · rintro rfl; exact l1Norm_zero

private noncomputable instance instMetricSpaceTreePt {v₀ : cell G 0} :
    MetricSpace (TreePt G v₀) where
  dist a b := l1Norm (embed G a - embed G b)
  dist_self a := by simp [l1Norm_zero]
  dist_comm a b := by
    have h : embed G a - embed G b = -(embed G b - embed G a) := (neg_sub _ _).symm
    rw [h, l1Norm_neg]
  dist_triangle a b c := by
    have h : embed G a - embed G c = (embed G a - embed G b) + (embed G b - embed G c) := by abel
    rw [h]; exact l1Norm_add_le _ _
  eq_of_dist_eq_zero h :=
    embed_injective G (sub_eq_zero.mp ((l1Norm_eq_zero_iff _).mp h))

private lemma treeDist_eq {v₀ : cell G 0} (a b : TreePt G v₀) :
    dist a b = l1Norm (embed G a - embed G b) := rfl

private lemma treeDist_edge_same {v₀ : cell G 0} (d : DEd G) (w : List (DEd G))
    (hw : IsRedWalk G v₀ (d :: w)) {t₁ t₂ : ℝ}
    (ht₁0 : 0 < t₁) (ht₁1 : t₁ ≤ 1) (ht₂0 : 0 < t₂) (ht₂1 : t₂ ≤ 1) :
    dist (TreePt.edge d w hw t₁ ht₁0 ht₁1) (TreePt.edge d w hw t₂ ht₂0 ht₂1) = |t₁ - t₂| := by
  classical
  rw [treeDist_eq]
  have hsub : embed G (TreePt.edge d w hw t₁ ht₁0 ht₁1) - embed G (TreePt.edge d w hw t₂ ht₂0 ht₂1) =
      Finsupp.single (d :: w) (t₁ - t₂) := by
    simp only [embed, add_sub_add_right_eq_sub, ← Finsupp.single_sub]
  rw [hsub, l1Norm_eq_sum _ (s := {d :: w}) Finsupp.support_single_subset]
  simp

private lemma treeDist_edge_parent {v₀ : cell G 0} (d : DEd G) (w : List (DEd G))
    (hw : IsRedWalk G v₀ (d :: w)) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    dist (TreePt.edge d w hw t ht0 ht1) (treeVertex G w (isRedWalk_tail G hw)) = t := by
  classical
  rw [treeDist_eq, embed_vertex]
  have hsub : embed G (TreePt.edge d w hw t ht0 ht1) - walkVec G w =
      Finsupp.single (d :: w) t := by
    simp only [embed, add_sub_cancel_right]
  rw [hsub, l1Norm_eq_sum _ (s := {d :: w}) Finsupp.support_single_subset]
  simp [abs_of_pos ht0]

private lemma treeDist_edge_child {v₀ : cell G 0} (d : DEd G) (w : List (DEd G))
    (hw : IsRedWalk G v₀ (d :: w)) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    dist (TreePt.edge d w hw t ht0 ht1) (treeVertex G (d :: w) hw) = 1 - t := by
  rw [treeVertex, treeDist_edge_same, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht1)]

private lemma treeDist_vertices_ge_one {v₀ : cell G 0} {w₁ w₂ : List (DEd G)}
    (hw₁ : IsRedWalk G v₀ w₁) (hw₂ : IsRedWalk G v₀ w₂) (hne : w₁ ≠ w₂) :
    1 ≤ dist (treeVertex G w₁ hw₁) (treeVertex G w₂ hw₂) := by
  rw [treeDist_eq, embed_vertex, embed_vertex]
  have hex : ∃ u : List (DEd G), |walkVec G w₁ u - walkVec G w₂ u| = 1 := by
    by_cases h1 : w₁ ≠ [] ∧ ¬ (w₁ <:+ w₂)
    · refine ⟨w₁, ?_⟩
      rw [walkVec_apply, walkVec_apply, if_pos ⟨h1.1, List.suffix_rfl⟩, if_neg (fun h => h1.2 h.2)]
      norm_num
    · have h2 : w₂ ≠ [] ∧ ¬ (w₂ <:+ w₁) := by
        constructor
        · intro h2nil; subst h2nil
          have h1ne : w₁ ≠ [] := hne
          exact h1 ⟨h1ne, fun h => h1ne (List.suffix_nil.mp h)⟩
        · intro hsuf
          have h1suf : w₁ <:+ w₂ := by
            by_cases h1nil : w₁ = []
            · subst h1nil; exact List.nil_suffix
            · by_contra hns; exact h1 ⟨h1nil, hns⟩
          obtain ⟨l, hl⟩ := h1suf
          have hlen : w₁.length = w₂.length := le_antisymm (by have := congrArg List.length hl; simp [List.length_append] at this; omega) hsuf.length_le
          have hl0 : l = [] := List.eq_nil_of_length_eq_zero (by have := congrArg List.length hl; simp [List.length_append] at this; omega)
          subst hl0; exact hne (by simpa using hl)
      refine ⟨w₂, ?_⟩
      rw [walkVec_apply, walkVec_apply, if_neg (fun h => h2.2 h.2), if_pos ⟨h2.1, List.suffix_rfl⟩]
      norm_num
  obtain ⟨u, hu⟩ := hex
  calc (1 : ℝ) = |(walkVec G w₁ - walkVec G w₂) u| := by
        simpa using hu.symm
    _ ≤ l1Norm (walkVec G w₁ - walkVec G w₂) :=
        abs_apply_le_l1Norm _ u

/- Characterization of small open balls `ball (treeVertex w) ε` (`ε ≤ 1/4`). -/
private lemma mem_ball_vertex_iff {v₀ : cell G 0} {w : List (DEd G)} (hw : IsRedWalk G v₀ w)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) (a : TreePt G v₀) :
    dist a (treeVertex G w hw) < ε ↔
      a = treeVertex G w hw ∨
      (∃ (d : DEd G) (w' : List (DEd G)) (hw' : IsRedWalk G v₀ (d :: w')) (t : ℝ)
        (ht0 : 0 < t) (ht1 : t < 1),
        w = d :: w' ∧ a = TreePt.edge d w' hw' t ht0 ht1.le ∧ 1 - t < ε) ∨
      (∃ (d : DEd G) (hw' : IsRedWalk G v₀ (d :: w)) (t : ℝ)
        (ht0 : 0 < t) (ht1 : t < 1),
        a = TreePt.edge d w hw' t ht0 ht1.le ∧ t < ε) := by
  constructor
  · intro hlt
    cases a with
    | root =>
      cases w with
      | nil => exact Or.inl rfl
      | cons d w' =>
        exfalso
        have hge : 1 ≤ dist (TreePt.root (G := G) (v₀ := v₀)) (treeVertex G (d :: w') hw) :=
          treeDist_vertices_ge_one G IsRedWalk.nil hw (by simp)
        linarith
    | edge d₁ w₁ hw₁ t ht0 ht1 =>
      by_cases ht_eq1 : t = 1
      · subst ht_eq1
        have heq_w : d₁ :: w₁ = w := by
          by_contra hne
          have hge := treeDist_vertices_ge_one G hw₁ hw hne
          change 1 ≤ dist (TreePt.edge d₁ w₁ hw₁ 1 zero_lt_one le_rfl) (treeVertex G w hw) at hge
          linarith
        subst heq_w
        exact Or.inl rfl
      · have ht_lt1 : t < 1 := lt_of_le_of_ne ht1 ht_eq1
        by_cases hdw : d₁ :: w₁ = w
        · right; left
          exact ⟨d₁, w₁, hw₁, t, ht0, ht_lt1, hdw.symm, rfl, by
            subst hdw; rwa [treeDist_edge_child] at hlt⟩
        · by_cases hw1 : w₁ = w
          · subst hw1
            right; right
            exact ⟨d₁, hw₁, t, ht0, ht_lt1, rfl, by rwa [treeDist_edge_parent] at hlt⟩
          · -- Neither `d₁ :: w₁ = w` nor `w₁ = w`: then some coordinate differs by `≥ 1` or `t` + `1-t` ≥ 1!
            exfalso
            rw [treeDist_eq, embed_vertex] at hlt
            -- Compare `w₁` vs `w`!
            by_cases hw1_suf : w₁ <:+ w
            · have hw_ne : w ≠ [] := by intro h; subst h; exact hw1 (List.suffix_nil.mp hw1_suf)
              have hnot_suf : ¬ (w <:+ w₁) := fun h => by
                obtain ⟨l, hl⟩ := hw1_suf
                have hlen : w₁.length = w.length := le_antisymm (by have := congrArg List.length hl; simp [List.length_append] at this; omega) h.length_le
                have hl0 : l = [] := List.eq_nil_of_length_eq_zero (by have := congrArg List.length hl; simp [List.length_append] at this; omega)
                subst hl0; exact hw1 (by simpa using hl)
              have h1 := abs_apply_le_l1Norm (embed G (TreePt.edge d₁ w₁ hw₁ t ht0 ht1) - walkVec G w) w
              simp only [Finsupp.coe_sub, Pi.sub_apply, embed_edge_apply, walkVec_apply,
                if_neg (Ne.symm hdw), if_neg (fun h : w ≠ [] ∧ w <:+ w₁ => hnot_suf h.2),
                if_pos (show w ≠ [] ∧ w <:+ w from ⟨hw_ne, List.suffix_rfl⟩)] at h1
              norm_num at h1; linarith
            · have hw1_ne : w₁ ≠ [] := fun h => hw1_suf (h ▸ List.nil_suffix)
              have h1 := abs_apply_le_l1Norm (embed G (TreePt.edge d₁ w₁ hw₁ t ht0 ht1) - walkVec G w) w₁
              have hne_d1w1 : w₁ ≠ d₁ :: w₁ := fun h => by have := congrArg List.length h; simp at this
              simp only [Finsupp.coe_sub, Pi.sub_apply, embed_edge_apply, walkVec_apply,
                if_neg hne_d1w1, if_pos (show w₁ ≠ [] ∧ w₁ <:+ w₁ from ⟨hw1_ne, List.suffix_rfl⟩),
                if_neg (fun h : w₁ ≠ [] ∧ w₁ <:+ w => hw1_suf h.2)] at h1
              norm_num at h1; linarith
  · rintro (rfl | ⟨d, w', hw', t, ht0, ht1, rfl, rfl, hlt⟩ | ⟨d, hw', t, ht0, ht1, rfl, hlt⟩)
    · simpa using hε0
    · rwa [treeDist_edge_child]
    · rwa [treeDist_edge_parent]

/- Contraction of `TreePt G v₀` to `TreePt.root`. -/
private noncomputable def truncWalk {v₀ : cell G 0} :
    (w : List (DEd G)) → IsRedWalk G v₀ w → (r : ℝ) → 0 ≤ r → r ≤ (w.length : ℝ) → TreePt G v₀
  | [], _, _, _, _ => TreePt.root
  | d :: w', hw, r, hr0, hrlen =>
    if h : r ≤ (w'.length : ℝ) then
      truncWalk w' (isRedWalk_tail G hw) r hr0 h
    else
      TreePt.edge d w' hw (r - (w'.length : ℝ)) (by linarith)
        (by simp only [List.length_cons, Nat.cast_succ] at hrlen; linarith)

private lemma embed_truncWalk {v₀ : cell G 0} (w : List (DEd G)) (hw : IsRedWalk G v₀ w)
    (r : ℝ) (hr0 : 0 ≤ r) (hrlen : r ≤ (w.length : ℝ)) (u : List (DEd G)) :
    embed G (truncWalk G w hw r hr0 hrlen) u =
      max 0 (min (walkVec G w u) (r - ((u.length - 1 : ℕ) : ℝ))) := by
  induction w with
  | nil =>
    simp only [truncWalk, embed, walkVec, Finsupp.coe_zero, Pi.zero_apply]
    have hr_eq : r = 0 := le_antisymm (by simpa using hrlen) hr0
    subst hr_eq
    have hle : (0 : ℝ) - ((u.length - 1 : ℕ) : ℝ) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) (u.length - 1)]
    rw [min_eq_right hle, max_eq_left hle]
  | cons d w' ih =>
    unfold truncWalk
    split_ifs with h
    · rw [ih (isRedWalk_tail G hw) h]
      by_cases hu : u = d :: w'
      · subst hu
        have hnsuf : ¬ (d :: w' <:+ w') := fun hs => by have := hs.length_le; simp at this
        have hleft : walkVec G w' (d :: w') = 0 := by
          rw [walkVec_apply, if_neg (fun hs => hnsuf hs.2)]
        have hright : walkVec G (d :: w') (d :: w') = 1 := by
          rw [walkVec_apply, if_pos ⟨List.cons_ne_nil _ _, List.suffix_rfl⟩]
        have hsub_le : r - (((d :: w').length - 1 : ℕ) : ℝ) ≤ 0 := by
          simp only [List.length_cons, Nat.add_sub_cancel]; linarith
        rw [hleft, hright, min_eq_right (le_trans hsub_le zero_le_one), min_eq_right hsub_le,
          max_eq_left hsub_le]
      · have heq : walkVec G (d :: w') u = walkVec G w' u := by
          simp only [walkVec, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, if_neg (Ne.symm hu), zero_add]
        rw [heq]
    · push_neg at h
      rw [embed_edge_apply, walkVec_apply]
      by_cases hu : u = d :: w'
      · subst hu
        simp only [↓reduceIte, List.length_cons, Nat.add_sub_cancel]
        have hle1 : r - (w'.length : ℝ) ≤ 1 := by
          simp only [List.length_cons, Nat.cast_succ] at hrlen; linarith
        have hgt0 : 0 ≤ r - (w'.length : ℝ) := by linarith
        rw [if_pos ⟨List.cons_ne_nil _ _, List.suffix_rfl⟩, min_eq_right hle1, max_eq_right hgt0]
      · simp only [if_neg hu]
        have hiff : u <:+ d :: w' ↔ u <:+ w' := by
          rw [List.suffix_cons_iff]; exact ⟨fun hx => hx.resolve_left hu, Or.inr⟩
        by_cases hs : u ≠ [] ∧ u <:+ w'
        · rw [if_pos hs, if_pos ⟨hs.1, hiff.mpr hs.2⟩]
          have hulen : 1 ≤ u.length := List.length_pos_iff.mpr hs.1
          have hule : u.length ≤ w'.length := hs.2.length_le
          have hge1 : (1 : ℝ) ≤ r - ((u.length - 1 : ℕ) : ℝ) := by
            have : ((u.length - 1 : ℕ) : ℝ) + 1 ≤ (w'.length : ℝ) := by exact_mod_cast (show u.length - 1 + 1 ≤ w'.length by omega)
            linarith
          rw [min_eq_left hge1, max_eq_right zero_le_one]
        · rw [if_neg hs, if_neg (fun hx => hs ⟨hx.1, hiff.mp hx.2⟩)]
          have : min (0 : ℝ) (r - ((u.length - 1 : ℕ) : ℝ)) ≤ 0 := min_le_left _ _
          exact (max_eq_left this).symm

private noncomputable def treeLen {v₀ : cell G 0} : TreePt G v₀ → ℝ
  | TreePt.root => 0
  | TreePt.edge _ w _ t _ _ => (w.length : ℝ) + t

private lemma treeLen_eq_l1Norm {v₀ : cell G 0} (a : TreePt G v₀) :
    treeLen G a = l1Norm (embed G a) := by
  classical
  cases a with
  | root => simp [treeLen, embed, l1Norm_zero]
  | edge d w hw t ht0 ht1 =>
    have hwalk : ∀ l : List (DEd G), l1Norm (walkVec G l) = (l.length : ℝ) := by
      intro l
      induction l with
      | nil => simp [walkVec, l1Norm_zero]
      | cons d' l' ih =>
        have hdisj : (d' :: l') ∉ (walkVec G l').support := by
          rw [Finsupp.mem_support_iff, not_not, walkVec_apply, if_neg]
          intro h; have := h.2.length_le; simp at this
        let s := insert (d' :: l') (walkVec G l').support
        have hsub1 : (Finsupp.single (d' :: l') (1 : ℝ) + walkVec G l').support ⊆ s :=
          Finsupp.support_add.trans (Finset.union_subset
            (Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)))
            (Finset.subset_insert _ _))
        rw [walkVec, l1Norm_eq_sum _ hsub1, Finset.sum_insert hdisj]
        have hterm0 : |(Finsupp.single (d' :: l') (1 : ℝ) + walkVec G l') (d' :: l')| = 1 := by
          simp [Finsupp.notMem_support_iff.mp hdisj]
        have hrest : ∑ x ∈ (walkVec G l').support,
            |(Finsupp.single (d' :: l') (1 : ℝ) + walkVec G l') x| =
            l1Norm (walkVec G l') := by
          rw [l1Norm_eq_sum _ Finset.Subset.rfl]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hne : d' :: l' ≠ x := fun h => hdisj (h ▸ hx)
          simp [Finsupp.add_apply, Finsupp.single_eq_of_ne hne.symm]
        rw [hterm0, hrest, ih, List.length_cons, Nat.cast_succ, add_comm]
    have hdisj : (d :: w) ∉ (walkVec G w).support := by
      rw [Finsupp.mem_support_iff, not_not, walkVec_apply, if_neg]
      intro h; have := h.2.length_le; simp at this
    let s := insert (d :: w) (walkVec G w).support
    have hsub1 : (Finsupp.single (d :: w) t + walkVec G w).support ⊆ s :=
      Finsupp.support_add.trans (Finset.union_subset
        (Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)))
        (Finset.subset_insert _ _))
    rw [treeLen, embed, l1Norm_eq_sum _ hsub1, Finset.sum_insert hdisj]
    have hterm0 : |(Finsupp.single (d :: w) t + walkVec G w) (d :: w)| = t := by
      simp [Finsupp.notMem_support_iff.mp hdisj, abs_of_pos ht0]
    have hrest : ∑ x ∈ (walkVec G w).support,
        |(Finsupp.single (d :: w) t + walkVec G w) x| =
        l1Norm (walkVec G w) := by
      rw [l1Norm_eq_sum _ Finset.Subset.rfl]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hne : d :: w ≠ x := fun h => hdisj (h ▸ hx)
      simp [Finsupp.add_apply, Finsupp.single_eq_of_ne hne.symm]
    rw [hterm0, hrest, hwalk w, add_comm]

private lemma abs_treeLen_sub_le {v₀ : cell G 0} (a b : TreePt G v₀) :
    |treeLen G a - treeLen G b| ≤ dist a b := by
  rw [treeLen_eq_l1Norm, treeLen_eq_l1Norm, treeDist_eq]
  rw [abs_le]
  constructor
  · have h := l1Norm_add_le (embed G a) (embed G b - embed G a)
    have heq : embed G a + (embed G b - embed G a) = embed G b := by abel
    rw [heq, show embed G b - embed G a = -(embed G a - embed G b) from (neg_sub _ _).symm, l1Norm_neg] at h
    linarith
  · have h := l1Norm_add_le (embed G b) (embed G a - embed G b)
    have heq : embed G b + (embed G a - embed G b) = embed G a := by abel
    rw [heq] at h
    linarith

private noncomputable def treeContractFun {v₀ : cell G 0} (p : I × TreePt G v₀) : TreePt G v₀ :=
  match p.2 with
  | TreePt.root => TreePt.root
  | TreePt.edge d w hw t ht0 ht1 =>
    truncWalk G (d :: w) hw ((1 - (p.1 : ℝ)) * ((w.length : ℝ) + t))
      (mul_nonneg (sub_nonneg.mpr p.1.2.2) (by linarith [Nat.cast_nonneg (α := ℝ) w.length]))
      (by
        have h1 : (w.length : ℝ) + t ≤ ((d :: w).length : ℝ) := by
          simp only [List.length_cons, Nat.cast_succ]; linarith
        have h2 : (1 - (p.1 : ℝ)) * ((w.length : ℝ) + t) ≤ (w.length : ℝ) + t :=
          mul_le_of_le_one_left (by linarith [Nat.cast_nonneg (α := ℝ) w.length]) (sub_le_self 1 p.1.2.1)
        linarith)

private lemma embed_treeContractFun {v₀ : cell G 0} (s : I) (a : TreePt G v₀) (u : List (DEd G)) :
    embed G (treeContractFun G (s, a)) u =
      max 0 (min (embed G a u) ((1 - (s : ℝ)) * treeLen G a - ((u.length - 1 : ℕ) : ℝ))) := by
  cases a with
  | root =>
    simp only [treeContractFun, treeLen, embed, Finsupp.coe_zero, Pi.zero_apply, mul_zero]
    have hle : (0 : ℝ) - ((u.length - 1 : ℕ) : ℝ) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) (u.length - 1)]
    rw [min_eq_right hle, max_eq_left hle]
  | edge d w hw t ht0 ht1 =>
    dsimp only [treeContractFun, treeLen]
    rw [embed_truncWalk]
    by_cases hu : u = d :: w
    · subst hu
      rw [embed_edge_apply, walkVec_apply, if_pos rfl, if_pos ⟨List.cons_ne_nil _ _, List.suffix_rfl⟩]
      simp only [List.length_cons, Nat.add_sub_cancel]
      have hr_le : (1 - (s : ℝ)) * ((w.length : ℝ) + t) ≤ (w.length : ℝ) + t :=
        mul_le_of_le_one_left (by linarith [Nat.cast_nonneg (α := ℝ) w.length]) (sub_le_self 1 s.2.1)
      have hsub_le_t : (1 - (s : ℝ)) * ((w.length : ℝ) + t) - (w.length : ℝ) ≤ t := by linarith
      rw [min_eq_right (le_trans hsub_le_t ht1), min_eq_right hsub_le_t]
    · have heq : walkVec G (d :: w) u = embed G (TreePt.edge d w hw t ht0 ht1) u := by
        rw [walkVec_apply, embed_edge_apply, if_neg hu]
        have hiff : u <:+ d :: w ↔ u <:+ w := by
          rw [List.suffix_cons_iff]; exact ⟨fun hx => hx.resolve_left hu, Or.inr⟩
        by_cases hs : u ≠ [] ∧ u <:+ w
        · rw [if_pos hs, if_pos ⟨hs.1, hiff.mpr hs.2⟩]
        · rw [if_neg hs, if_neg (fun hx => hs ⟨hx.1, hiff.mp hx.2⟩)]
      rw [heq]

private lemma treeContractFun_zero {v₀ : cell G 0} (a : TreePt G v₀) :
    treeContractFun G (0, a) = a := by
  apply embed_injective G
  ext u
  rw [embed_treeContractFun]
  have h1 : (1 - ((0 : I) : ℝ)) * treeLen G a = treeLen G a := by simp
  rw [h1]
  cases a with
  | root =>
    simp only [treeLen, embed, Finsupp.coe_zero, Pi.zero_apply]
    have hle : (0 : ℝ) - ((u.length - 1 : ℕ) : ℝ) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) (u.length - 1)]
    rw [min_eq_right hle, max_eq_left hle]
  | edge d w hw t ht0 ht1 =>
    rw [embed_edge_apply]
    dsimp only [treeLen]
    by_cases hu : u = d :: w
    · subst hu
      simp only [↓reduceIte, List.length_cons, Nat.add_sub_cancel]
      have : (w.length : ℝ) + t - (w.length : ℝ) = t := by ring
      rw [this, min_self, max_eq_right ht0.le]
    · simp only [if_neg hu]
      by_cases hs : u ≠ [] ∧ u <:+ w
      · rw [if_pos hs]
        have hulen : 1 ≤ u.length := List.length_pos_iff.mpr hs.1
        have hule : u.length ≤ w.length := hs.2.length_le
        have hge1 : (1 : ℝ) ≤ (w.length : ℝ) + t - ((u.length - 1 : ℕ) : ℝ) := by
          have : ((u.length - 1 : ℕ) : ℝ) + 1 ≤ (w.length : ℝ) := by exact_mod_cast (show u.length - 1 + 1 ≤ w.length by omega)
          linarith
        rw [min_eq_left hge1, max_eq_right zero_le_one]
      · rw [if_neg hs]
        exact max_eq_left (min_le_left _ _)

private lemma treeContractFun_one {v₀ : cell G 0} (a : TreePt G v₀) :
    treeContractFun G (1, a) = TreePt.root := by
  apply embed_injective G
  ext u
  rw [embed_treeContractFun]
  have h0 : (1 - ((1 : I) : ℝ)) * treeLen G a = 0 := by simp
  rw [h0]
  have hle : (0 : ℝ) - ((u.length - 1 : ℕ) : ℝ) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) (u.length - 1)]
  rw [min_eq_right (le_trans hle (embed_nonneg G a u)), max_eq_left hle]
  simp [embed]

private lemma continuous_treeContractFun {v₀ : cell G 0} :
    Continuous (treeContractFun G (v₀ := v₀)) := by
  classical
  rw [Metric.continuous_iff]
  rintro ⟨s, a⟩ ε hε
  let N : ℝ := ((embed G a).support.card : ℝ)
  let L : ℝ := treeLen G a
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hL0 : 0 ≤ L := by dsimp only [L]; rw [treeLen_eq_l1Norm]; exact l1Norm_nonneg _
  let C : ℝ := 1 + N + N * L
  have hCpos : 0 < C := by positivity
  refine ⟨ε / (2 * C), by positivity, ?_⟩
  rintro ⟨s', a'⟩ hdist
  have hds : dist s' s < ε / (2 * C) := lt_of_le_of_lt (le_max_left _ _) hdist
  have hda : dist a' a < ε / (2 * C) := lt_of_le_of_lt (le_max_right _ _) hdist
  have hds_abs : |(s' : ℝ) - (s : ℝ)| < ε / (2 * C) := by simpa [Subtype.dist_eq, Real.dist_eq] using hds
  -- Pointwise Lipschitz bound on `embed (H (s', a')) u - embed (H (s, a)) u`!
  let r := (1 - (s : ℝ)) * treeLen G a
  let r' := (1 - (s' : ℝ)) * treeLen G a'
  have hr_diff : |r' - r| ≤ dist a' a + L * |(s' : ℝ) - (s : ℝ)| := by
    have hcalc : r' - r = (1 - (s' : ℝ)) * (treeLen G a' - treeLen G a) - ((s' : ℝ) - (s : ℝ)) * L := by
      dsimp only [r, r', L]; ring
    rw [hcalc]
    have h1 : |(1 - (s' : ℝ)) * (treeLen G a' - treeLen G a)| ≤ dist a' a := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr s'.2.2)]
      calc (1 - (s' : ℝ)) * |treeLen G a' - treeLen G a|
          ≤ 1 * dist a' a := mul_le_mul (sub_le_self 1 s'.2.1) (abs_treeLen_sub_le G a' a) (abs_nonneg _) zero_le_one
        _ = dist a' a := one_mul _
    have h2 : |((s' : ℝ) - (s : ℝ)) * L| = L * |(s' : ℝ) - (s : ℝ)| := by
      rw [abs_mul, abs_of_nonneg hL0, mul_comm]
    calc |(1 - (s' : ℝ)) * (treeLen G a' - treeLen G a) - ((s' : ℝ) - (s : ℝ)) * L|
        ≤ |(1 - (s' : ℝ)) * (treeLen G a' - treeLen G a)| + |((s' : ℝ) - (s : ℝ)) * L| := abs_sub _ _
      _ ≤ dist a' a + L * |(s' : ℝ) - (s : ℝ)| := by linarith
  let S := (embed G a).support ∪ (embed G a').support ∪
    (embed G (treeContractFun G (s, a))).support ∪ (embed G (treeContractFun G (s', a'))).support
  have hSsub_H : (embed G (treeContractFun G (s', a')) - embed G (treeContractFun G (s, a))).support ⊆ S :=
    Finsupp.support_sub.trans (Finset.union_subset (Finset.subset_union_right)
      (Finset.subset_union_right.trans Finset.subset_union_left))
  have hSsub_a : (embed G a' - embed G a).support ⊆ S :=
    Finsupp.support_sub.trans (Finset.union_subset
      (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left))
      (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)))
  have hbound : dist (treeContractFun G (s', a')) (treeContractFun G (s, a)) ≤
      dist a' a + N * |r' - r| := by
    rw [treeDist_eq, l1Norm_eq_sum _ hSsub_H, treeDist_eq, l1Norm_eq_sum _ hSsub_a]
    have hpt : ∀ u ∈ S,
        |(embed G (treeContractFun G (s', a')) - embed G (treeContractFun G (s, a))) u| ≤
        |(embed G a' - embed G a) u| + if u ∈ (embed G a).support then |r' - r| else 0 := by
      intro u _
      simp only [Finsupp.coe_sub, Pi.sub_apply, embed_treeContractFun]
      change |max 0 (min (embed G a' u) (r' - ((u.length - 1 : ℕ) : ℝ))) -
              max 0 (min (embed G a u) (r - ((u.length - 1 : ℕ) : ℝ)))| ≤ _
      by_cases hu : u ∈ (embed G a).support
      · rw [if_pos hu]
        have hmax_lip : ∀ x y : ℝ, |max 0 x - max 0 y| ≤ |x - y| := fun x y => by
          rw [abs_le]; constructor <;> [skip; skip]
          · cases le_total 0 x <;> cases le_total 0 y <;> simp_all [max_eq_left, max_eq_right] <;> linarith [neg_abs_le (x - y), le_abs_self (x - y)]
          · cases le_total 0 x <;> cases le_total 0 y <;> simp_all [max_eq_left, max_eq_right] <;> linarith [neg_abs_le (x - y), le_abs_self (x - y)]
        have hmin_lip : ∀ x₁ x₂ y₁ y₂ : ℝ, |min x₁ y₁ - min x₂ y₂| ≤ |x₁ - x₂| + |y₁ - y₂| := fun x₁ x₂ y₁ y₂ => by
          have h1 : |min x₁ y₁ - min x₂ y₁| ≤ |x₁ - x₂| := by
            rw [abs_le]; constructor <;>
            · cases le_total x₁ y₁ <;> cases le_total x₂ y₁ <;> simp_all [min_eq_left, min_eq_right] <;> linarith [neg_abs_le (x₁ - x₂), le_abs_self (x₁ - x₂)]
          have h2 : |min x₂ y₁ - min x₂ y₂| ≤ |y₁ - y₂| := by
            rw [abs_le]; constructor <;>
            · cases le_total x₂ y₁ <;> cases le_total x₂ y₂ <;> simp_all [min_eq_left, min_eq_right] <;> linarith [neg_abs_le (y₁ - y₂), le_abs_self (y₁ - y₂)]
          calc |min x₁ y₁ - min x₂ y₂| = |(min x₁ y₁ - min x₂ y₁) + (min x₂ y₁ - min x₂ y₂)| := by ring_nf
            _ ≤ |min x₁ y₁ - min x₂ y₁| + |min x₂ y₁ - min x₂ y₂| := abs_add_le _ _
            _ ≤ |x₁ - x₂| + |y₁ - y₂| := add_le_add h1 h2
        calc |max 0 (min (embed G a' u) (r' - ((u.length - 1 : ℕ) : ℝ))) -
              max 0 (min (embed G a u) (r - ((u.length - 1 : ℕ) : ℝ)))|
            ≤ |min (embed G a' u) (r' - ((u.length - 1 : ℕ) : ℝ)) -
               min (embed G a u) (r - ((u.length - 1 : ℕ) : ℝ))| := hmax_lip _ _
          _ ≤ |embed G a' u - embed G a u| + |(r' - ((u.length - 1 : ℕ) : ℝ)) - (r - ((u.length - 1 : ℕ) : ℝ))| := hmin_lip _ _ _ _
          _ = |embed G a' u - embed G a u| + |r' - r| := by ring_nf
      · rw [if_neg hu, add_zero]
        have ha0 : embed G a u = 0 := Finsupp.notMem_support_iff.mp hu
        rw [ha0, sub_zero, max_eq_left (min_le_left _ _), sub_zero,
          abs_of_nonneg (le_max_left _ _), abs_of_nonneg (embed_nonneg G a' u)]
        exact max_le (embed_nonneg G a' u) (min_le_left _ _)
    calc ∑ u ∈ S, |(embed G (treeContractFun G (s', a')) - embed G (treeContractFun G (s, a))) u|
        ≤ ∑ u ∈ S, (|(embed G a' - embed G a) u| + if u ∈ (embed G a).support then |r' - r| else 0) :=
          Finset.sum_le_sum hpt
      _ = (∑ u ∈ S, |(embed G a' - embed G a) u|) + ∑ u ∈ S, (if u ∈ (embed G a).support then |r' - r| else 0) :=
          Finset.sum_add_distrib
      _ = (∑ u ∈ S, |(embed G a' - embed G a) u|) + N * |r' - r| := by
          congr 1
          rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr
            (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))]
          simp [N]
  calc dist (treeContractFun G (s', a')) (treeContractFun G (s, a))
      ≤ dist a' a + N * (dist a' a + L * |(s' : ℝ) - (s : ℝ)|) := by
        linarith [mul_le_mul_of_nonneg_left hr_diff hN0]
    _ = (1 + N) * dist a' a + (N * L) * |(s' : ℝ) - (s : ℝ)| := by ring
    _ ≤ (1 + N) * (ε / (2 * C)) + (N * L) * (ε / (2 * C)) :=
        add_le_add (mul_le_mul_of_nonneg_left hda.le (by linarith))
          (mul_le_mul_of_nonneg_left hds_abs.le (mul_nonneg hN0 hL0))
    _ = C * (ε / (2 * C)) := by dsimp only [C]; ring
    _ = ε / 2 := by field_simp [hCpos.ne']
    _ < ε := half_lt_self hε

/- Projection `treeProj : TreePt G v₀ → G` and open stars in `G`. -/
private noncomputable def treeProj {v₀ : cell G 0} : TreePt G v₀ → G
  | TreePt.root => ⟨map (C := G) 0 v₀ ![], closedCell_subset_complex 0 v₀ (by rw [closedCell_zero_eq_singleton]; rfl)⟩
  | TreePt.edge d _ _ t ht0 ht1 => ⟨dmap G d t, closedCell_subset_complex 1 d.1 (dmap_mem_closedCell G ht0.le ht1)⟩

private lemma treeProj_vertex {v₀ : cell G 0} (w : List (DEd G)) (hw : IsRedWalk G v₀ w) :
    (treeProj G (treeVertex G w hw)).1 = map (C := G) 0 (endV G v₀ w) ![] := by
  cases w with
  | nil => rfl
  | cons d w' => exact dmap_one G d

private def openStar (ε : ℝ) (v : cell G 0) : Set X :=
  {z ∈ G | z = map (C := G) 0 v ![] ∨
    (∃ e : cell G 1, edgeSrc G e = v ∧ ∃ u : Fin 1 → ℝ, -1 < u 0 ∧ u 0 < -1 + 2 * ε ∧ map (C := G) 1 e u = z) ∨
    (∃ e : cell G 1, edgeTgt G e = v ∧ ∃ u : Fin 1 → ℝ, 1 - 2 * ε < u 0 ∧ u 0 < 1 ∧ map (C := G) 1 e u = z)}

private lemma isOpen_openStar_subtype (hno2 : ∀ k ≥ 2, IsEmpty (cell G k))
    (v : cell G 0) {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) :
    IsOpen {z : G | z.1 ∈ openStar G ε v} := by
  let A : Set X := G \ openStar G ε v
  have hAG : A ⊆ G := Set.sdiff_subset
  have hAcl : IsClosed A := by
    refine (CWComplex.closed G A hAG).mpr fun k j => ?_
    match k with
    | 0 =>
      rw [closedCell_zero_eq_singleton]
      by_cases hjv : j = v
      · subst hjv
        have hemp : A ∩ {map (C := G) 0 j ![]} = ∅ := by
          ext z; simp only [A, Set.mem_inter_iff, Set.mem_diff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨hzG, hnot⟩, rfl⟩
          exact hnot ⟨hzG, Or.inl rfl⟩
        rw [hemp]; exact isClosed_empty
      · have heq : A ∩ {map (C := G) 0 j ![]} = {map (C := G) 0 j ![]} := by
          refine Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr ⟨closedCell_subset_complex 0 j (by rw [closedCell_zero_eq_singleton]; rfl), ?_⟩)
          rintro ⟨_, h0 | ⟨e, _, u, hu1, hu2, hm⟩ | ⟨e, _, u, hu1, hu2, hm⟩⟩
          · exact hjv (RelCWComplex.injective_map_zero G h0)
          · have hub : u ∈ Metric.ball (0 : Fin 1 → ℝ) 1 := by
              rw [Metric.mem_ball, dist_zero_right, Pi.norm_def]
              have hsup : Finset.univ.sup (fun i : Fin 1 => ‖u i‖₊) = ‖u 0‖₊ := by simp [Finset.univ_unique, Fin.default_eq_zero]
              rw [hsup]; simp only [coe_nnnorm, Real.norm_eq_abs, abs_lt]; constructor <;> linarith
            exact Set.disjoint_left.mp (disjoint_openCell_of_ne (by simp))
              (show map (C := G) 0 j ![] ∈ openCell (C := G) 0 j by rw [openCell_zero_eq_singleton]; rfl)
              ⟨u, hub, hm⟩
          · have hub : u ∈ Metric.ball (0 : Fin 1 → ℝ) 1 := by
              rw [Metric.mem_ball, dist_zero_right, Pi.norm_def]
              have hsup : Finset.univ.sup (fun i : Fin 1 => ‖u i‖₊) = ‖u 0‖₊ := by simp [Finset.univ_unique, Fin.default_eq_zero]
              rw [hsup]; simp only [coe_nnnorm, Real.norm_eq_abs, abs_lt]; constructor <;> linarith
            exact Set.disjoint_left.mp (disjoint_openCell_of_ne (by simp))
              (show map (C := G) 0 j ![] ∈ openCell (C := G) 0 j by rw [openCell_zero_eq_singleton]; rfl)
              ⟨u, hub, hm⟩
        rw [heq]; exact isClosed_singleton
    | 1 =>
      -- `A ∩ closedCell 1 j = map 1 j '' K_j` for a closed subset `K_j` of `closedBall 0 1`!
      let a_lo : ℝ := if edgeSrc G j = v then -1 + 2 * ε else -1
      let a_hi : ℝ := if edgeTgt G j = v then 1 - 2 * ε else 1
      let Kj : Set (Fin 1 → ℝ) := {u | a_lo ≤ u 0 ∧ u 0 ≤ a_hi}
      have hKj_sub : Kj ⊆ Metric.closedBall (0 : Fin 1 → ℝ) 1 := by
        intro u ⟨hlo, hhi⟩
        rw [Metric.mem_closedBall, dist_zero_right, Pi.norm_def]
        have hsup : Finset.univ.sup (fun i : Fin 1 => ‖u i‖₊) = ‖u 0‖₊ := by simp [Finset.univ_unique, Fin.default_eq_zero]
        rw [hsup]; simp only [coe_nnnorm, Real.norm_eq_abs, abs_le]
        have hlo' : -1 ≤ a_lo := by dsimp only [a_lo]; split_ifs <;> linarith
        have hhi' : a_hi ≤ 1 := by dsimp only [a_hi]; split_ifs <;> linarith
        constructor <;> linarith
      have hKj_closed : IsClosed Kj :=
        (isClosed_le continuous_const (continuous_apply 0)).inter (isClosed_le (continuous_apply 0) continuous_const)
      have hKj_compact : IsCompact Kj :=
        (isCompact_closedBall (0 : Fin 1 → ℝ) 1).of_isClosed_subset hKj_closed hKj_sub
      have hheq : A ∩ closedCell (C := G) 1 j = map (C := G) 1 j '' Kj := by
        ext z
        constructor
        · rintro ⟨⟨hzG, hnot⟩, ⟨u, hu, rfl⟩⟩
          have hu_le : |u 0| ≤ 1 := by
            rw [Metric.mem_closedBall, dist_zero_right, Pi.norm_def] at hu
            have hsup : Finset.univ.sup (fun i : Fin 1 => ‖u i‖₊) = ‖u 0‖₊ := by simp [Finset.univ_unique, Fin.default_eq_zero]
            rw [hsup] at hu; simpa [Real.norm_eq_abs] using hu
          have ⟨hu_ge, hu_le1⟩ := abs_le.mp hu_le
          refine ⟨u, ⟨?_, ?_⟩, rfl⟩
          · dsimp only [a_lo]; split_ifs with hs
            · by_contra hlt; push_neg at hlt
              by_cases hu_eq : u 0 = -1
              · have hu' : u = fun _ => -1 := by ext i; fin_cases i; exact hu_eq
                exact hnot ⟨hzG, Or.inl (by rw [hu', ← map_edgeSrc, hs])⟩
              · exact hnot ⟨hzG, Or.inr (Or.inl ⟨j, hs, u, lt_of_le_of_ne hu_ge (Ne.symm hu_eq), hlt, rfl⟩)⟩
            · exact hu_ge
          · dsimp only [a_hi]; split_ifs with ht
            · by_contra hgt; push_neg at hgt
              by_cases hu_eq : u 0 = 1
              · have hu' : u = fun _ => 1 := by ext i; fin_cases i; exact hu_eq
                exact hnot ⟨hzG, Or.inl (by rw [hu', ← map_edgeTgt, ht])⟩
              · exact hnot ⟨hzG, Or.inr (Or.inr ⟨j, ht, u, hgt, lt_of_le_of_ne hu_le1 hu_eq, rfl⟩)⟩
            · exact hu_le1
        · rintro ⟨u, ⟨hlo, hhi⟩, rfl⟩
          have hu_cb : u ∈ Metric.closedBall (0 : Fin 1 → ℝ) 1 := hKj_sub ⟨hlo, hhi⟩
          refine ⟨⟨closedCell_subset_complex 1 j ⟨u, hu_cb, rfl⟩, ?_⟩, ⟨u, hu_cb, rfl⟩⟩
          rintro ⟨_, h0 | ⟨e, hes, u', hu'1, hu'2, hm⟩ | ⟨e, het, u', hu'1, hu'2, hm⟩⟩
          · -- `map 1 j u = map 0 v ![]` forces `u 0 = -1` (with `edgeSrc j = v`) or `u 0 = 1` (with `edgeTgt j = v`), impossible in `Kj`!
            have hnot_open : map (C := G) 1 j u ∉ openCell (C := G) 1 j := by
              rw [h0]
              exact Set.disjoint_left.mp (disjoint_openCell_of_ne (by simp))
                (show map (C := G) 0 v ![] ∈ openCell (C := G) 0 v by rw [openCell_zero_eq_singleton]; rfl)
            have hu_eq : u 0 = -1 ∨ u 0 = 1 := by
              by_contra hnot
              push_neg at hnot
              have hu_le : |u 0| ≤ 1 := by
                rw [Metric.mem_closedBall, dist_zero_right, Pi.norm_def] at hu_cb
                have hsup : Finset.univ.sup (fun i : Fin 1 => ‖u i‖₊) = ‖u 0‖₊ := by simp [Finset.univ_unique, Fin.default_eq_zero]
                rw [hsup] at hu_cb; simpa [Real.norm_eq_abs] using hu_cb
              have hub : u ∈ Metric.ball (0 : Fin 1 → ℝ) 1 := by
                rw [Metric.mem_ball, dist_zero_right, Pi.norm_def]
                have hsup : Finset.univ.sup (fun i : Fin 1 => ‖u i‖₊) = ‖u 0‖₊ := by simp [Finset.univ_unique, Fin.default_eq_zero]
                rw [hsup]; simp only [coe_nnnorm, Real.norm_eq_abs, abs_lt]
                have ⟨h1, h2⟩ := abs_le.mp hu_le
                exact ⟨lt_of_le_of_ne h1 (Ne.symm hnot.1), lt_of_le_of_ne h2 hnot.2⟩
              exact hnot_open ⟨u, hub, rfl⟩
            rcases hu_eq with hneg | hpos
            · have hu' : u = fun _ => -1 := by ext i; fin_cases i; exact hneg
              rw [hu', ← map_edgeSrc] at h0
              have hs : edgeSrc G j = v := RelCWComplex.injective_map_zero G h0
              simp only [a_lo, if_pos hs] at hlo; linarith
            · have hu' : u = fun _ => 1 := by ext i; fin_cases i; exact hpos
              rw [hu', ← map_edgeTgt] at h0
              have ht : edgeTgt G j = v := RelCWComplex.injective_map_zero G h0
              simp only [a_hi, if_pos ht] at hhi; linarith
          · have hu'b : u' ∈ Metric.ball (0 : Fin 1 → ℝ) 1 := by
              rw [Metric.mem_ball, dist_zero_right, Pi.norm_def]
              have hsup : Finset.univ.sup (fun i : Fin 1 => ‖u' i‖₊) = ‖u' 0‖₊ := by simp [Finset.univ_unique, Fin.default_eq_zero]
              rw [hsup]; simp only [coe_nnnorm, Real.norm_eq_abs, abs_lt]; constructor <;> linarith
            have hopen' : map (C := G) 1 j u ∈ openCell (C := G) 1 e := ⟨u', hu'b, hm⟩
            have hub : u ∈ Metric.ball (0 : Fin 1 → ℝ) 1 := by
              by_contra hnb
              have hus : u ∈ Metric.sphere (0 : Fin 1 → ℝ) 1 := by
                rw [Metric.mem_sphere]; rw [Metric.mem_closedBall] at hu_cb; rw [Metric.mem_ball] at hnb; linarith
              exact Set.disjoint_left.mp (disjoint_skeleton_openCell (show (0 : ℕ∞) < (1 : ℕ) by norm_num))
                (cellFrontier_subset_skeleton 0 j ⟨u, hus, rfl⟩) hopen'
            have hej : e = j := by
              by_contra hne
              exact Set.disjoint_left.mp (disjoint_openCell_of_ne (by simp [hne])) hopen' ⟨u, hub, rfl⟩
            subst hej
            have hu_eq : u' = u := by
              have h1 := (map (C := G) 1 e).left_inv (by rw [source_eq]; exact hu'b)
              have h2 := (map (C := G) 1 e).left_inv (by rw [source_eq]; exact hub)
              rw [← h1, hm, h2]
            subst hu_eq
            simp only [a_lo, if_pos hes] at hlo; linarith
          · have hu'b : u' ∈ Metric.ball (0 : Fin 1 → ℝ) 1 := by
              rw [Metric.mem_ball, dist_zero_right, Pi.norm_def]
              have hsup : Finset.univ.sup (fun i : Fin 1 => ‖u' i‖₊) = ‖u' 0‖₊ := by simp [Finset.univ_unique, Fin.default_eq_zero]
              rw [hsup]; simp only [coe_nnnorm, Real.norm_eq_abs, abs_lt]; constructor <;> linarith
            have hopen' : map (C := G) 1 j u ∈ openCell (C := G) 1 e := ⟨u', hu'b, hm⟩
            have hub : u ∈ Metric.ball (0 : Fin 1 → ℝ) 1 := by
              by_contra hnb
              have hus : u ∈ Metric.sphere (0 : Fin 1 → ℝ) 1 := by
                rw [Metric.mem_sphere]; rw [Metric.mem_closedBall] at hu_cb; rw [Metric.mem_ball] at hnb; linarith
              exact Set.disjoint_left.mp (disjoint_skeleton_openCell (show (0 : ℕ∞) < (1 : ℕ) by norm_num))
                (cellFrontier_subset_skeleton 0 j ⟨u, hus, rfl⟩) hopen'
            have hej : e = j := by
              by_contra hne
              exact Set.disjoint_left.mp (disjoint_openCell_of_ne (by simp [hne])) hopen' ⟨u, hub, rfl⟩
            subst hej
            have hu_eq : u' = u := by
              have h1 := (map (C := G) 1 e).left_inv (by rw [source_eq]; exact hu'b)
              have h2 := (map (C := G) 1 e).left_inv (by rw [source_eq]; exact hub)
              rw [← h1, hm, h2]
            subst hu_eq
            simp only [a_hi, if_pos het] at hhi; linarith
      rw [hheq]
      exact (hKj_compact.image_of_continuousOn ((continuousOn (C := G) 1 j).mono hKj_sub)).isClosed
    | m + 2 => exact (hno2 (m + 2) (by omega)).elim j
  have hcompl : {z : G | z.1 ∈ openStar G ε v} = (Subtype.val ⁻¹' A)ᶜ := by
    ext z; simp [A, z.2]
  rw [hcompl]
  exact (hAcl.preimage continuous_subtype_val).isOpen_compl

private lemma isOpen_openCell_one_subtype (hno2 : ∀ k ≥ 2, IsEmpty (cell G k))
    (e : cell G 1) :
    IsOpen {z : G | z.1 ∈ openCell (C := G) 1 e} := by
  let A : Set X := G \ openCell (C := G) 1 e
  have hAcl : IsClosed A := by
    refine (CWComplex.closed G A Set.sdiff_subset).mpr fun k j => ?_
    match k with
    | 0 =>
      have hsub : closedCell (C := G) 0 j ⊆ A := fun z hz => by
        refine ⟨closedCell_subset_complex 0 j hz, ?_⟩
        rw [closedCell_zero_eq_singleton, ← openCell_zero_eq_singleton] at hz
        exact Set.disjoint_left.mp (disjoint_openCell_of_ne (by simp)) hz
      rw [Set.inter_eq_right.mpr hsub]; exact isClosed_closedCell
    | 1 =>
      by_cases hje : j = e
      · subst hje
        have heq : A ∩ closedCell (C := G) 1 j = cellFrontier (C := G) 1 j := by
          ext z; constructor
          · rintro ⟨⟨_, hnot⟩, hcl⟩
            rw [← cellFrontier_union_openCell_eq_closedCell] at hcl
            exact hcl.resolve_right hnot
          · intro hfr
            refine ⟨⟨cellFrontier_subset_complex 1 j hfr, ?_⟩, cellFrontier_subset_closedCell 1 j hfr⟩
            exact Set.disjoint_left.mp (disjoint_skeleton_openCell (show (0 : ℕ∞) < (1 : ℕ) by norm_num))
              (cellFrontier_subset_skeleton 0 j hfr)
        rw [heq]; exact isClosed_cellFrontier
      · have hsub : closedCell (C := G) 1 j ⊆ A := fun z hz => by
          refine ⟨closedCell_subset_complex 1 j hz, ?_⟩
          rw [← cellFrontier_union_openCell_eq_closedCell] at hz
          rcases hz with hfr | hop
          · exact Set.disjoint_left.mp (disjoint_skeleton_openCell (show (0 : ℕ∞) < (1 : ℕ) by norm_num))
              (cellFrontier_subset_skeleton 0 j hfr)
          · exact Set.disjoint_left.mp (disjoint_openCell_of_ne (by simp [hje])) hop
        rw [Set.inter_eq_right.mpr hsub]; exact isClosed_closedCell
    | m + 2 => exact (hno2 (m + 2) (by omega)).elim j
  have hcompl : {z : G | z.1 ∈ openCell (C := G) 1 e} = (Subtype.val ⁻¹' A)ᶜ := by
    ext z; simp [A, z.2]
  rw [hcompl]
  exact (hAcl.preimage continuous_subtype_val).isOpen_compl

private lemma continuous_treeProj (hfin1 : _root_.Finite (cell G 1))
    {v₀ : cell G 0} :
    Continuous (treeProj G (v₀ := v₀)) := by
  classical
  haveI := hfin1
  rw [continuous_iff_continuousAt]
  intro a
  -- Case 1: `a` is in the interior of an edge (`0 < t < 1`); Case 2: `a` is a vertex `treeVertex w hw`!
  have hvertex_cont : ∀ (w : List (DEd G)) (hw : IsRedWalk G v₀ w),
      ContinuousAt (treeProj G (v₀ := v₀)) (treeVertex G w hw) := by
    intro w hw
    rw [continuousAt_def]
    intro U hU
    rw [Metric.mem_nhds_iff]
    rw [_root_.mem_nhds_iff] at hU
    obtain ⟨W, hWU, hWopen, hmemW⟩ := hU
    -- For each directed edge `d : DEd G` with `dsrc d = endV w`, `t ↦ ⟨dmap d t, _⟩` is continuous at `0`!
    -- For each directed edge `d : DEd G` with `dtgt d = endV w`, `t ↦ ⟨dmap d t, _⟩` is continuous at `1`!
    have hcont_d : ∀ d : DEd G, Continuous (fun t : I =>
        (⟨dmap G d (t : ℝ), closedCell_subset_complex 1 d.1 (dmap_mem_closedCell G t.2.1 t.2.2)⟩ : G)) := by
      intro d
      refine Continuous.subtype_mk ?_ _
      have hcoord : Continuous (fun t : I => (fun _ : Fin 1 => dcoord d.2 (t : ℝ))) :=
        continuous_pi fun _ => by
          cases d.2
          · simp only [dcoord, Bool.false_eq_true, ↓reduceIte]
            exact (continuous_const.mul continuous_subtype_val).sub continuous_const
          · simp only [dcoord, ↓reduceIte]
            exact continuous_const.sub (continuous_const.mul continuous_subtype_val)
      refine (continuousOn (C := G) 1 d.1).comp_continuous hcoord fun t => ?_
      rw [Metric.mem_closedBall, dist_zero_right, Pi.norm_def]
      have hsup : Finset.univ.sup (fun _ : Fin 1 => ‖dcoord d.2 (t : ℝ)‖₊) = ‖dcoord d.2 (t : ℝ)‖₊ := by
        simp [Finset.univ_unique, Fin.default_eq_zero]
      rw [hsup]; simpa [Real.norm_eq_abs] using dcoord_mem_Icc (b := d.2) t.2.1 t.2.2
    -- Since `DEd G` is finite (`Finite (cell G 1)`), find uniform `δ ∈ (0, 1/4]`!
    have : _root_.Finite (DEd G) := inferInstance
    let S_d : Finset (DEd G) := Set.toFinite (Set.univ : Set (DEd G)) |>.toFinset
    have hδ_ex : ∀ d : DEd G, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧
        (dsrc G d = endV G v₀ w → ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < δ →
          (⟨dmap G d (t : ℝ), closedCell_subset_complex 1 d.1 (dmap_mem_closedCell G t.2.1 t.2.2)⟩ : G) ∈ W) ∧
        (dtgt G d = endV G v₀ w → ∀ t : I, 1 - δ < (t : ℝ) → (t : ℝ) < 1 →
          (⟨dmap G d (t : ℝ), closedCell_subset_complex 1 d.1 (dmap_mem_closedCell G t.2.1 t.2.2)⟩ : G) ∈ W) := by
      intro d
      have h1 : ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ 1 / 4 ∧
          (dsrc G d = endV G v₀ w → ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < δ₁ →
            (⟨dmap G d (t : ℝ), closedCell_subset_complex 1 d.1 (dmap_mem_closedCell G t.2.1 t.2.2)⟩ : G) ∈ W) := by
        by_cases hs : dsrc G d = endV G v₀ w
        · have h0W : (⟨dmap G d (0 : I), closedCell_subset_complex 1 d.1 (dmap_mem_closedCell G le_rfl zero_le_one)⟩ : G) ∈ W := by
            convert hmemW using 1
            exact Subtype.ext ((dmap_zero G d).trans (by rw [hs, treeProj_vertex]))
          have hnhds : W ∈ nhds (⟨dmap G d (0 : I), closedCell_subset_complex 1 d.1 (dmap_mem_closedCell G le_rfl zero_le_one)⟩ : G) :=
            hWopen.mem_nhds h0W
          have hpre := (hcont_d d).continuousAt (x := (0 : I)) |>.preimage_mem_nhds hnhds
          rw [Metric.mem_nhds_iff] at hpre
          obtain ⟨δ₀, hδ₀, hball⟩ := hpre
          refine ⟨min δ₀ (1 / 4), lt_min hδ₀ (by norm_num), min_le_right _ _, fun _ t ht0 htδ => ?_⟩
          have hti : t ∈ Metric.ball (0 : I) δ₀ := by
            rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]; simp [abs_of_pos ht0]
            exact lt_of_lt_of_le htδ (min_le_left _ _)
          exact hball hti
        · exact ⟨1 / 4, by norm_num, le_rfl, fun h => absurd h hs⟩
      have h2 : ∃ δ₂ : ℝ, 0 < δ₂ ∧ δ₂ ≤ 1 / 4 ∧
          (dtgt G d = endV G v₀ w → ∀ t : I, 1 - δ₂ < (t : ℝ) → (t : ℝ) < 1 →
            (⟨dmap G d (t : ℝ), closedCell_subset_complex 1 d.1 (dmap_mem_closedCell G t.2.1 t.2.2)⟩ : G) ∈ W) := by
        by_cases ht : dtgt G d = endV G v₀ w
        · have h1W : (⟨dmap G d (1 : I), closedCell_subset_complex 1 d.1 (dmap_mem_closedCell G zero_le_one le_rfl)⟩ : G) ∈ W := by
            convert hmemW using 1
            exact Subtype.ext ((dmap_one G d).trans (by rw [ht, treeProj_vertex]))
          have hnhds : W ∈ nhds (⟨dmap G d (1 : I), closedCell_subset_complex 1 d.1 (dmap_mem_closedCell G zero_le_one le_rfl)⟩ : G) :=
            hWopen.mem_nhds h1W
          have hpre := (hcont_d d).continuousAt (x := (1 : I)) |>.preimage_mem_nhds hnhds
          rw [Metric.mem_nhds_iff] at hpre
          obtain ⟨δ₀, hδ₀, hball⟩ := hpre
          refine ⟨min δ₀ (1 / 4), lt_min hδ₀ (by norm_num), min_le_right _ _, fun _ t ht1δ ht1 => ?_⟩
          have hti : t ∈ Metric.ball (1 : I) δ₀ := by
            rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_one, abs_of_neg (by linarith)]
            have := min_le_left δ₀ (1 / 4 : ℝ); linarith
          exact hball hti
        · exact ⟨1 / 4, by norm_num, le_rfl, fun h => absurd h ht⟩
      obtain ⟨δ₁, hδ₁0, hδ₁, hW1⟩ := h1
      obtain ⟨δ₂, hδ₂0, hδ₂, hW2⟩ := h2
      exact ⟨min δ₁ δ₂, lt_min hδ₁0 hδ₂0, (min_le_left _ _).trans hδ₁,
        fun hs t ht0 hlt => hW1 hs t ht0 (lt_of_lt_of_le hlt (min_le_left _ _)),
        fun ht t hgt ht1 => hW2 ht t (lt_of_le_of_lt (by linarith [min_le_right δ₁ δ₂]) hgt) ht1⟩
    choose δf hδf_pos hδf_le hδf_src hδf_tgt using hδ_ex
    let δ : ℝ := if hne : S_d.Nonempty then S_d.inf' hne δf else 1 / 4
    have hδpos : 0 < δ := by
      dsimp only [δ]; split_ifs with hne
      · exact (Finset.lt_inf'_iff hne).mpr fun d _ => hδf_pos d
      · norm_num
    have hδle : δ ≤ 1 / 4 := by
      dsimp only [δ]; split_ifs with hne
      · obtain ⟨d, hd⟩ := hne; exact (Finset.inf'_le δf hd).trans (hδf_le d)
      · exact le_rfl
    have hδ_le_d : ∀ d : DEd G, δ ≤ δf d := fun d => by
      dsimp only [δ]
      have hd : d ∈ S_d := by simp [S_d]
      rw [dif_pos ⟨d, hd⟩]
      exact Finset.inf'_le δf hd
    refine ⟨δ, hδpos, fun a' ha' => hWU ?_⟩
    rw [Metric.mem_ball, mem_ball_vertex_iff G hw hδpos hδle] at ha'
    rcases ha' with rfl | ⟨d, w', hw', t, ht0, ht1, rfl, rfl, hlt⟩ | ⟨d, hw', t, ht0, ht1, rfl, hlt⟩
    · exact hmemW
    · exact hδf_tgt d rfl ⟨t, ht0.le, ht1.le⟩ (by linarith [hδ_le_d d]) ht1
    · exact hδf_src d (isRedWalk_dsrc G hw') ⟨t, ht0.le, ht1.le⟩ ht0 (lt_of_lt_of_le hlt (hδ_le_d d))
  cases a with
  | root => exact hvertex_cont [] IsRedWalk.nil
  | edge d w hw t ht0 ht1 =>
    by_cases ht_eq1 : t = 1
    · subst ht_eq1; exact hvertex_cont (d :: w) hw
    · have ht_lt1 : t < 1 := lt_of_le_of_ne ht1 ht_eq1
      -- On the open ball of radius `min t (1 - t)` around `a`, every point lies on the SAME edge `d :: w`!
      let ρ : ℝ := min t (1 - t)
      have hρpos : 0 < ρ := lt_min ht0 (sub_pos.mpr ht_lt1)
      rw [continuousAt_def]
      intro U hU
      rw [Metric.mem_nhds_iff]
      have hcont_edge : Continuous (fun s : I =>
          (⟨dmap G d (s : ℝ), closedCell_subset_complex 1 d.1 (dmap_mem_closedCell G s.2.1 s.2.2)⟩ : G)) := by
        refine Continuous.subtype_mk ?_ _
        have hcoord : Continuous (fun s : I => (fun _ : Fin 1 => dcoord d.2 (s : ℝ))) :=
          continuous_pi fun _ => by
            cases d.2
            · simp only [dcoord, Bool.false_eq_true, ↓reduceIte]
              exact (continuous_const.mul continuous_subtype_val).sub continuous_const
            · simp only [dcoord, ↓reduceIte]
              exact continuous_const.sub (continuous_const.mul continuous_subtype_val)
        refine (continuousOn (C := G) 1 d.1).comp_continuous hcoord fun s => ?_
        rw [Metric.mem_closedBall, dist_zero_right, Pi.norm_def]
        have hsup : Finset.univ.sup (fun _ : Fin 1 => ‖dcoord d.2 (s : ℝ)‖₊) = ‖dcoord d.2 (s : ℝ)‖₊ := by
          simp [Finset.univ_unique, Fin.default_eq_zero]
        rw [hsup]; simpa [Real.norm_eq_abs] using dcoord_mem_Icc (b := d.2) s.2.1 s.2.2
      have hpre := hcont_edge.continuousAt (x := ⟨t, ht0.le, ht1⟩) |>.preimage_mem_nhds hU
      rw [Metric.mem_nhds_iff] at hpre
      obtain ⟨δ₀, hδ₀, hball⟩ := hpre
      refine ⟨min ρ δ₀, lt_min hρpos hδ₀, fun a' ha' => ?_⟩
      -- Any `a'` with `dist a' (edge d w hw t) < ρ = min t (1 - t)` MUST be `edge d w hw t'` with `|t' - t| < δ₀`!
      have hsame : ∃ (t' : ℝ) (ht'0 : 0 < t') (ht'1 : t' ≤ 1),
          a' = TreePt.edge d w hw t' ht'0 ht'1 ∧ |t' - t| < δ₀ := by
        have hlt_ρ : dist a' (TreePt.edge d w hw t ht0 ht1) < ρ := lt_of_lt_of_le ha' (min_le_left _ _)
        have hcoord_lt : |embed G a' (d :: w) - t| < ρ := by
          have h1 := abs_apply_le_l1Norm (embed G a' - embed G (TreePt.edge d w hw t ht0 ht1)) (d :: w)
          simp only [Finsupp.coe_sub, Pi.sub_apply, embed_edge_apply, ↓reduceIte] at h1
          exact lt_of_le_of_lt h1 hlt_ρ
        have hpos_coord : 0 < embed G a' (d :: w) := by
          have := (abs_lt.mp hcoord_lt).1; linarith [min_le_left t (1 - t)]
        have hlt1_coord : embed G a' (d :: w) < 1 := by
          have := (abs_lt.mp hcoord_lt).2; linarith [min_le_right t (1 - t)]
        cases a' with
        | root => simp [embed] at hpos_coord
        | edge d' w' hw' t' ht'0 ht'1 =>
          rw [embed_edge_apply] at hpos_coord hlt1_coord
          split_ifs at hpos_coord hlt1_coord with heq hsuf
          · cases heq
            refine ⟨t', ht'0, ht'1, rfl, ?_⟩
            rw [Metric.mem_ball, treeDist_edge_same] at ha'
            exact lt_of_lt_of_le ha' (min_le_right _ _)
          · linarith
          · linarith
      obtain ⟨t', ht'0, ht'1, rfl, hdt⟩ := hsame
      exact hball (show (⟨t', ht'0.le, ht'1⟩ : I) ∈ Metric.ball ⟨t, ht0.le, ht1⟩ δ₀ by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]; exact hdt)

/- `treeProj` is a covering map `IsCoveringMap (treeProj G (v₀ := v₀))`! -/
private lemma isCoveringMap_treeProj (hfin1 : _root_.Finite (cell G 1))
    (hno2 : ∀ k ≥ 2, IsEmpty (cell G k)) {v₀ : cell G 0} :
    IsCoveringMap (treeProj G (v₀ := v₀)) := by
  classical
  intro y
  have hy_open : ∃ k : ℕ, ∃ j : cell G k, y.1 ∈ openCell (C := G) k j := by
    have hyG : y.1 ∈ ⋃ n, ⋃ j, openCell (C := G) n j := by
      rw [CWComplex.iUnion_openCell_eq_complex]; exact y.2
    simpa [Set.mem_iUnion] using hyG
  obtain ⟨k, j, hyj⟩ := hy_open
  cases k with
  | zero =>
    -- Vertex `j : cell G 0`: evenly covered over `U = {z : G | z.1 ∈ openStar (1/4) j}`!
    rw [openCell_zero_eq_singleton] at hyj
    let U : Set G := {z : G | z.1 ∈ openStar G (1 / 4) j}
    have hyU : y ∈ U := ⟨y.2, Or.inl hyj⟩
    have hUopen : IsOpen U := isOpen_openStar_subtype G hno2 j (by norm_num) le_rfl
    let FIdx := {w : List (DEd G) // IsRedWalk G v₀ w ∧ endV G v₀ w = j}
    letI : TopologicalSpace FIdx := ⊥
    haveI : DiscreteTopology FIdx := ⟨rfl⟩
    -- Characterize `treeProj ⁻¹' U = ⋃ w : FIdx, ball (treeVertex w) (1/4)`!
    have hpre_iff : ∀ a : TreePt G v₀, treeProj G a ∈ U ↔
        ∃ w : FIdx, dist a (treeVertex G w.1 w.2.1) < 1 / 4 := by
      intro a
      constructor
      · intro haU
        rcases haU with ⟨_, h0 | ⟨e, hes, u, hu1, hu2, hm⟩ | ⟨e, het, u, hu1, hu2, hm⟩⟩
        · -- `treeProj a = map 0 j ![]`, so `a` must be a vertex with `endV = j`!
          cases a with
          | root =>
            have hjv₀ : j = v₀ := RelCWComplex.injective_map_zero G h0.symm
            exact ⟨⟨[], IsRedWalk.nil, hjv₀.symm⟩, by simp [treeVertex]⟩
          | edge d w hw t ht0 ht1 =>
            have ht_eq1 : t = 1 := by
              by_contra hne
              have hop := dmap_mem_openCell G (d := d) ht0 (lt_of_le_of_ne ht1 hne)
              change dmap G d t = map (C := G) 0 j ![] at h0
              rw [h0] at hop
              exact Set.disjoint_left.mp (disjoint_openCell_of_ne (by simp))
                (show map (C := G) 0 j ![] ∈ openCell (C := G) 0 j by rw [openCell_zero_eq_singleton]; rfl) hop
            subst ht_eq1
            change dmap G d 1 = map (C := G) 0 j ![] at h0
            rw [dmap_one] at h0
            have hdj : dtgt G d = j := RelCWComplex.injective_map_zero G h0
            exact ⟨⟨d :: w, hw, hdj⟩, by simp [treeVertex]⟩
        · -- `treeProj a = map 1 e u` with `edgeSrc e = j` and `-1 < u 0 < -1/2`!
          have hub : u ∈ Metric.ball (0 : Fin 1 → ℝ) 1 := by
            rw [Metric.mem_ball, dist_zero_right, Pi.norm_def]
            have hsup : Finset.univ.sup (fun i : Fin 1 => ‖u i‖₊) = ‖u 0‖₊ := by simp [Finset.univ_unique, Fin.default_eq_zero]
            rw [hsup]; simp only [coe_nnnorm, Real.norm_eq_abs, abs_lt]; constructor <;> linarith
          cases a with
          | root =>
            exfalso
            exact Set.disjoint_left.mp (disjoint_openCell_of_ne (by simp))
              (show map (C := G) 0 v₀ ![] ∈ openCell (C := G) 0 v₀ by rw [openCell_zero_eq_singleton]; rfl)
              ⟨u, hub, hm⟩
          | edge d w hw t ht0 ht1 =>
            have ht_lt1 : t < 1 := by
              by_contra hge
              have ht_eq1 : t = 1 := le_antisymm ht1 (not_lt.mp hge)
              subst ht_eq1
              change map (C := G) 1 e u = dmap G d 1 at hm
              rw [dmap_one] at hm
              exact Set.disjoint_left.mp (disjoint_openCell_of_ne (by simp))
                (show map (C := G) 0 (dtgt G d) ![] ∈ openCell (C := G) 0 (dtgt G d) by rw [openCell_zero_eq_singleton]; rfl)
                ⟨u, hub, hm⟩
            have hopen_a := dmap_mem_openCell G (d := d) ht0 ht_lt1
            have hde : d.1 = e := by
              by_contra hne
              exact Set.disjoint_left.mp (disjoint_openCell_of_ne (by simp [hne])) hopen_a ⟨u, hub, hm⟩
            cases d with
            | mk e' b =>
              dsimp only at hde; subst hde
              have hcoord_eq : dcoord b t = u 0 := by
                have h1 := (map (C := G) 1 e').left_inv (by rw [source_eq]; exact hub)
                have h2 := (map (C := G) 1 e').left_inv (by
                  rw [source_eq, Metric.mem_ball, dist_zero_right, Pi.norm_def]
                  have hsup : Finset.univ.sup (fun _ : Fin 1 => ‖dcoord b t‖₊) = ‖dcoord b t‖₊ := by simp [Finset.univ_unique, Fin.default_eq_zero]
                  rw [hsup]; simpa [Real.norm_eq_abs] using dcoord_mem_Ioo ht0 ht_lt1)
                have hfeq : (fun _ : Fin 1 => dcoord b t) = u := by
                  rw [← h2, ← h1]; exact congrArg (map (C := G) 1 e').symm hm.symm
                exact congrFun hfeq 0
              cases b
              · -- `b = false`: `2*t - 1 = u 0 < -1/2`, so `t < 1/4` and `endV w = dsrc (e', false) = edgeSrc e' = j`!
                simp only [dcoord, Bool.false_eq_true, ↓reduceIte] at hcoord_eq
                refine ⟨⟨w, isRedWalk_tail G hw, (isRedWalk_dsrc G hw).symm.trans hes⟩, ?_⟩
                rw [treeDist_edge_parent]; linarith
              · -- `b = true`: `1 - 2*t = u 0 < -1/2`, so `1 - t < 1/4` and `endV (d :: w) = dtgt (e', true) = edgeSrc e' = j`!
                simp only [dcoord, ↓reduceIte] at hcoord_eq
                refine ⟨⟨(e', true) :: w, hw, hes⟩, ?_⟩
                rw [treeDist_edge_child]; linarith
        · -- `treeProj a = map 1 e u` with `edgeTgt e = j` and `1/2 < u 0 < 1`!
          have hub : u ∈ Metric.ball (0 : Fin 1 → ℝ) 1 := by
            rw [Metric.mem_ball, dist_zero_right, Pi.norm_def]
            have hsup : Finset.univ.sup (fun i : Fin 1 => ‖u i‖₊) = ‖u 0‖₊ := by simp [Finset.univ_unique, Fin.default_eq_zero]
            rw [hsup]; simp only [coe_nnnorm, Real.norm_eq_abs, abs_lt]; constructor <;> linarith
          cases a with
          | root =>
            exfalso
            exact Set.disjoint_left.mp (disjoint_openCell_of_ne (by simp))
              (show map (C := G) 0 v₀ ![] ∈ openCell (C := G) 0 v₀ by rw [openCell_zero_eq_singleton]; rfl)
              ⟨u, hub, hm⟩
          | edge d w hw t ht0 ht1 =>
            have ht_lt1 : t < 1 := by
              by_contra hge
              have ht_eq1 : t = 1 := le_antisymm ht1 (not_lt.mp hge)
              subst ht_eq1
              change map (C := G) 1 e u = dmap G d 1 at hm
              rw [dmap_one] at hm
              exact Set.disjoint_left.mp (disjoint_openCell_of_ne (by simp))
                (show map (C := G) 0 (dtgt G d) ![] ∈ openCell (C := G) 0 (dtgt G d) by rw [openCell_zero_eq_singleton]; rfl)
                ⟨u, hub, hm⟩
            have hopen_a := dmap_mem_openCell G (d := d) ht0 ht_lt1
            have hde : d.1 = e := by
              by_contra hne
              exact Set.disjoint_left.mp (disjoint_openCell_of_ne (by simp [hne])) hopen_a ⟨u, hub, hm⟩
            cases d with
            | mk e' b =>
              dsimp only at hde; subst hde
              have hcoord_eq : dcoord b t = u 0 := by
                have h1 := (map (C := G) 1 e').left_inv (by rw [source_eq]; exact hub)
                have h2 := (map (C := G) 1 e').left_inv (by
                  rw [source_eq, Metric.mem_ball, dist_zero_right, Pi.norm_def]
                  have hsup : Finset.univ.sup (fun _ : Fin 1 => ‖dcoord b t‖₊) = ‖dcoord b t‖₊ := by simp [Finset.univ_unique, Fin.default_eq_zero]
                  rw [hsup]; simpa [Real.norm_eq_abs] using dcoord_mem_Ioo ht0 ht_lt1)
                have hfeq : (fun _ : Fin 1 => dcoord b t) = u := by
                  rw [← h2, ← h1]; exact congrArg (map (C := G) 1 e').symm hm.symm
                exact congrFun hfeq 0
              cases b
              · simp only [dcoord, Bool.false_eq_true, ↓reduceIte] at hcoord_eq
                refine ⟨⟨(e', false) :: w, hw, het⟩, ?_⟩
                rw [treeDist_edge_child]; linarith
              · simp only [dcoord, ↓reduceIte] at hcoord_eq
                refine ⟨⟨w, isRedWalk_tail G hw, (isRedWalk_dsrc G hw).symm.trans het⟩, ?_⟩
                rw [treeDist_edge_parent]; linarith
      · rintro ⟨⟨w, hw, hwe⟩, hlt⟩
        rw [mem_ball_vertex_iff G hw (by norm_num) le_rfl] at hlt
        rcases hlt with rfl | ⟨d, w', hw', t, ht0, ht1, rfl, rfl, h1t⟩ | ⟨d, hw', t, ht0, ht1, rfl, ht⟩
        · exact ⟨(treeProj G _).2, Or.inl (by rw [treeProj_vertex, hwe])⟩
        · cases d with
          | mk e b =>
            cases b
            · refine ⟨(treeProj G _).2, Or.inr (Or.inr ⟨e, hwe, fun _ => 2 * t - 1, by linarith, by linarith, rfl⟩)⟩
            · refine ⟨(treeProj G _).2, Or.inr (Or.inl ⟨e, hwe, fun _ => 1 - 2 * t, by linarith, by linarith, rfl⟩)⟩
        · cases d with
          | mk e b =>
            have hsrc_j : dsrc G (e, b) = j := (isRedWalk_dsrc G hw').trans hwe
            cases b
            · refine ⟨(treeProj G _).2, Or.inr (Or.inl ⟨e, hsrc_j, fun _ => 2 * t - 1, by linarith, by linarith, rfl⟩)⟩
            · refine ⟨(treeProj G _).2, Or.inr (Or.inr ⟨e, hsrc_j, fun _ => 1 - 2 * t, by linarith, by linarith, rfl⟩)⟩
    have huniq_w : ∀ (a : TreePt G v₀) (w₁ w₂ : FIdx),
        dist a (treeVertex G w₁.1 w₁.2.1) < 1 / 4 → dist a (treeVertex G w₂.1 w₂.2.1) < 1 / 4 → w₁ = w₂ := by
      intro a w₁ w₂ h1 h2
      by_contra hne
      have hge := treeDist_vertices_ge_one G w₁.2.1 w₂.2.1 (fun h => hne (Subtype.ext h))
      have htr := dist_triangle (treeVertex G w₁.1 w₁.2.1) a (treeVertex G w₂.1 w₂.2.1)
      rw [dist_comm (treeVertex G w₁.1 w₁.2.1) a] at htr
      linarith
    -- Construct the inverse lift `liftStar : U × FIdx → treeProj ⁻¹' U`!
    have hlift_ex : ∀ (z : U) (w : FIdx), ∃ a : TreePt G v₀,
        dist a (treeVertex G w.1 w.2.1) < 1 / 4 ∧ treeProj G a = z.1 := by
      intro ⟨z, hzU⟩ ⟨w, hw, hwe⟩
      rcases hzU with ⟨_, h0 | ⟨e, hes, u, hu1, hu2, hm⟩ | ⟨e, het, u, hu1, hu2, hm⟩⟩
      · refine ⟨treeVertex G w hw, by simp, Subtype.ext ?_⟩
        rw [treeProj_vertex, hwe, h0]
      · -- `z = map 1 e u` with `edgeSrc e = j`, `-1 < u 0 < -1/2`
        by_cases hback : w.head? = some (e, true)
        · cases w with
          | nil => simp at hback
          | cons d w' =>
            simp only [List.head?_cons, Option.some.injEq] at hback; subst hback
            let t : ℝ := (1 - u 0) / 2
            refine ⟨TreePt.edge (e, true) w' hw t (by dsimp only [t]; linarith) (by dsimp only [t]; linarith), ?_, Subtype.ext ?_⟩
            · rw [treeDist_edge_child]; dsimp only [t]; linarith
            · change map (C := G) 1 e (fun _ => 1 - 2 * ((1 - u 0) / 2)) = z.1
              have hu' : (fun _ : Fin 1 => 1 - 2 * ((1 - u 0) / 2)) = u := by
                ext i; rw [Subsingleton.elim i (0 : Fin 1)]; ring
              rw [hu', hm]
        · let t : ℝ := (u 0 + 1) / 2
          have hw' : IsRedWalk G v₀ ((e, false) :: w) :=
            IsRedWalk.cons (e, false) w hw (by simp [dsrc, hes, hwe]) (by simpa [drev] using hback)
          refine ⟨TreePt.edge (e, false) w hw' t (by dsimp only [t]; linarith) (by dsimp only [t]; linarith), ?_, Subtype.ext ?_⟩
          · rw [treeDist_edge_parent]; dsimp only [t]; linarith
          · change map (C := G) 1 e (fun _ => 2 * ((u 0 + 1) / 2) - 1) = z.1
            have hu' : (fun _ : Fin 1 => 2 * ((u 0 + 1) / 2) - 1) = u := by
              ext i; rw [Subsingleton.elim i (0 : Fin 1)]; ring
            rw [hu', hm]
      · -- `z = map 1 e u` with `edgeTgt e = j`, `1/2 < u 0 < 1`
        by_cases hback : w.head? = some (e, false)
        · cases w with
          | nil => simp at hback
          | cons d w' =>
            simp only [List.head?_cons, Option.some.injEq] at hback; subst hback
            let t : ℝ := (u 0 + 1) / 2
            refine ⟨TreePt.edge (e, false) w' hw t (by dsimp only [t]; linarith) (by dsimp only [t]; linarith), ?_, Subtype.ext ?_⟩
            · rw [treeDist_edge_child]; dsimp only [t]; linarith
            · change map (C := G) 1 e (fun _ => 2 * ((u 0 + 1) / 2) - 1) = z.1
              have hu' : (fun _ : Fin 1 => 2 * ((u 0 + 1) / 2) - 1) = u := by
                ext i; rw [Subsingleton.elim i (0 : Fin 1)]; ring
              rw [hu', hm]
        · let t : ℝ := (1 - u 0) / 2
          have hw' : IsRedWalk G v₀ ((e, true) :: w) :=
            IsRedWalk.cons (e, true) w hw (by simp [dsrc, het, hwe]) (by simpa [drev] using hback)
          refine ⟨TreePt.edge (e, true) w hw' t (by dsimp only [t]; linarith) (by dsimp only [t]; linarith), ?_, Subtype.ext ?_⟩
          · rw [treeDist_edge_parent]; dsimp only [t]; linarith
          · change map (C := G) 1 e (fun _ => 1 - 2 * ((1 - u 0) / 2)) = z.1
            have hu' : (fun _ : Fin 1 => 1 - 2 * ((1 - u 0) / 2)) = u := by
              ext i; rw [Subsingleton.elim i (0 : Fin 1)]; ring
            rw [hu', hm]
    -- Also uniqueness on each ball `ball (treeVertex w) (1/4)`: `treeProj` is injective on `ball (treeVertex w) (1/4)`!
    have hinj_ball : ∀ (w : FIdx) (a₁ a₂ : TreePt G v₀),
        dist a₁ (treeVertex G w.1 w.2.1) < 1 / 4 → dist a₂ (treeVertex G w.1 w.2.1) < 1 / 4 →
        treeProj G a₁ = treeProj G a₂ → a₁ = a₂ := by
      intro ⟨w, hw, hwe⟩ a₁ a₂ h1 h2 hpeq
      have hpval : (treeProj G a₁).1 = (treeProj G a₂).1 := congrArg Subtype.val hpeq
      rw [mem_ball_vertex_iff G hw (by norm_num) le_rfl] at h1 h2
      have hopen_ne_vert : ∀ (d : DEd G) (t : ℝ), 0 < t → t < 1 → dmap G d t ≠ map (C := G) 0 j ![] := fun d t ht0 ht1 h =>
        Set.disjoint_left.mp (disjoint_openCell_of_ne (by simp))
          (show map (C := G) 0 j ![] ∈ openCell (C := G) 0 j by rw [openCell_zero_eq_singleton]; rfl)
          (h ▸ dmap_mem_openCell G ht0 ht1)
      rcases h1 with rfl | ⟨d₁, w₁', hw₁', t₁, ht₁0, ht₁1, hw_eq1, rfl, h1t₁⟩ | ⟨d₁, hw₁', t₁, ht₁0, ht₁1, rfl, ht₁⟩
      · rcases h2 with rfl | ⟨d₂, w₂', hw₂', t₂, ht₂0, ht₂1, _, rfl, _⟩ | ⟨d₂, hw₂', t₂, ht₂0, ht₂1, rfl, _⟩
        · rfl
        · exfalso; rw [treeProj_vertex, hwe] at hpval; exact hopen_ne_vert d₂ t₂ ht₂0 ht₂1 hpval.symm
        · exfalso; rw [treeProj_vertex, hwe] at hpval; exact hopen_ne_vert d₂ t₂ ht₂0 ht₂1 hpval.symm
      · rcases h2 with rfl | ⟨d₂, w₂', hw₂', t₂, ht₂0, ht₂1, hw_eq2, rfl, h1t₂⟩ | ⟨d₂, hw₂', t₂, ht₂0, ht₂1, rfl, ht₂⟩
        · exfalso; rw [treeProj_vertex, hwe] at hpval; exact hopen_ne_vert d₁ t₁ ht₁0 ht₁1 hpval
        · have heq_dw : d₁ = d₂ ∧ w₁' = w₂' := by
            have := hw_eq1.symm.trans hw_eq2; exact List.cons.inj this
          rcases heq_dw with ⟨rfl, rfl⟩
          have hcoord : dcoord d₁.2 t₁ = dcoord d₁.2 t₂ := by
            have h1' := (map (C := G) 1 d₁.1).left_inv (by
              rw [source_eq, Metric.mem_ball, dist_zero_right, Pi.norm_def]
              have hsup : Finset.univ.sup (fun _ : Fin 1 => ‖dcoord d₁.2 t₁‖₊) = ‖dcoord d₁.2 t₁‖₊ := by simp [Finset.univ_unique, Fin.default_eq_zero]
              rw [hsup]; simpa [Real.norm_eq_abs] using dcoord_mem_Ioo ht₁0 ht₁1)
            have h2' := (map (C := G) 1 d₁.1).left_inv (by
              rw [source_eq, Metric.mem_ball, dist_zero_right, Pi.norm_def]
              have hsup : Finset.univ.sup (fun _ : Fin 1 => ‖dcoord d₁.2 t₂‖₊) = ‖dcoord d₁.2 t₂‖₊ := by simp [Finset.univ_unique, Fin.default_eq_zero]
              rw [hsup]; simpa [Real.norm_eq_abs] using dcoord_mem_Ioo ht₂0 ht₂1)
            have hfeq : (fun _ : Fin 1 => dcoord d₁.2 t₁) = (fun _ : Fin 1 => dcoord d₁.2 t₂) := by
              rw [← h1', ← h2']; exact congrArg (map (C := G) 1 d₁.1).symm hpval
            exact congrFun hfeq 0
          have ht_eq : t₁ = t₂ := by
            cases hb : d₁.2 <;> rw [hb] at hcoord <;> simp [dcoord] at hcoord <;> linarith
          subst ht_eq; rfl
        · -- One is incoming (`1 - t₁ < 1/4`), one is outgoing (`t₂ < 1/4`), SAME projection `dmap d₁ t₁ = dmap d₂ t₂`:
          -- Forces `d₁.1 = d₂.1` and `dcoord d₁.2 t₁ = dcoord d₂.2 t₂`; since `t₁ > 3/4` and `t₂ < 1/4`, forces `d₂ = drev d₁`, contradicting `hback`!
          exfalso
          change dmap G d₁ t₁ = dmap G d₂ t₂ at hpval
          have hde : d₁.1 = d₂.1 := by
            by_contra hne
            exact Set.disjoint_left.mp (disjoint_openCell_of_ne (by simp [hne]))
              (dmap_mem_openCell G ht₁0 ht₁1) (hpval.symm ▸ dmap_mem_openCell G ht₂0 ht₂1)
          cases d₁ with | mk e₁ b₁ => cases d₂ with | mk e₂ b₂ =>
          dsimp only at hde; subst hde
          have hcoord : dcoord b₁ t₁ = dcoord b₂ t₂ := by
            have h1' := (map (C := G) 1 e₁).left_inv (by
              rw [source_eq, Metric.mem_ball, dist_zero_right, Pi.norm_def]
              have hsup : Finset.univ.sup (fun _ : Fin 1 => ‖dcoord b₁ t₁‖₊) = ‖dcoord b₁ t₁‖₊ := by simp [Finset.univ_unique, Fin.default_eq_zero]
              rw [hsup]; simpa [Real.norm_eq_abs] using dcoord_mem_Ioo ht₁0 ht₁1)
            have h2' := (map (C := G) 1 e₁).left_inv (by
              rw [source_eq, Metric.mem_ball, dist_zero_right, Pi.norm_def]
              have hsup : Finset.univ.sup (fun _ : Fin 1 => ‖dcoord b₂ t₂‖₊) = ‖dcoord b₂ t₂‖₊ := by simp [Finset.univ_unique, Fin.default_eq_zero]
              rw [hsup]; simpa [Real.norm_eq_abs] using dcoord_mem_Ioo ht₂0 ht₂1)
            have hfeq : (fun _ : Fin 1 => dcoord b₁ t₁) = (fun _ : Fin 1 => dcoord b₂ t₂) := by
              rw [← h1', ← h2']; exact congrArg (map (C := G) 1 e₁).symm hpval
            exact congrFun hfeq 0
          have hback := isRedWalk_hback G hw₂'
          rw [hw_eq1] at hback
          cases b₁ <;> cases b₂ <;> simp [dcoord, drev] at hcoord hback <;> linarith
      · rcases h2 with rfl | ⟨d₂, w₂', hw₂', t₂, ht₂0, ht₂1, hw_eq2, rfl, h1t₂⟩ | ⟨d₂, hw₂', t₂, ht₂0, ht₂1, rfl, ht₂⟩
        · exfalso; rw [treeProj_vertex, hwe] at hpval; exact hopen_ne_vert d₁ t₁ ht₁0 ht₁1 hpval
        · exfalso
          change dmap G d₁ t₁ = dmap G d₂ t₂ at hpval
          have hde : d₁.1 = d₂.1 := by
            by_contra hne
            exact Set.disjoint_left.mp (disjoint_openCell_of_ne (by simp [hne]))
              (dmap_mem_openCell G ht₁0 ht₁1) (hpval.symm ▸ dmap_mem_openCell G ht₂0 ht₂1)
          cases d₁ with | mk e₁ b₁ => cases d₂ with | mk e₂ b₂ =>
          dsimp only at hde; subst hde
          have hcoord : dcoord b₁ t₁ = dcoord b₂ t₂ := by
            have h1' := (map (C := G) 1 e₁).left_inv (by
              rw [source_eq, Metric.mem_ball, dist_zero_right, Pi.norm_def]
              have hsup : Finset.univ.sup (fun _ : Fin 1 => ‖dcoord b₁ t₁‖₊) = ‖dcoord b₁ t₁‖₊ := by simp [Finset.univ_unique, Fin.default_eq_zero]
              rw [hsup]; simpa [Real.norm_eq_abs] using dcoord_mem_Ioo ht₁0 ht₁1)
            have h2' := (map (C := G) 1 e₁).left_inv (by
              rw [source_eq, Metric.mem_ball, dist_zero_right, Pi.norm_def]
              have hsup : Finset.univ.sup (fun _ : Fin 1 => ‖dcoord b₂ t₂‖₊) = ‖dcoord b₂ t₂‖₊ := by simp [Finset.univ_unique, Fin.default_eq_zero]
              rw [hsup]; simpa [Real.norm_eq_abs] using dcoord_mem_Ioo ht₂0 ht₂1)
            have hfeq : (fun _ : Fin 1 => dcoord b₁ t₁) = (fun _ : Fin 1 => dcoord b₂ t₂) := by
              rw [← h1', ← h2']; exact congrArg (map (C := G) 1 e₁).symm hpval
            exact congrFun hfeq 0
          have hback := isRedWalk_hback G hw₁'
          rw [hw_eq2] at hback
          cases b₁ <;> cases b₂ <;> simp [dcoord, drev] at hcoord hback <;> linarith
        · change dmap G d₁ t₁ = dmap G d₂ t₂ at hpval
          have hde : d₁.1 = d₂.1 := by
            by_contra hne
            exact Set.disjoint_left.mp (disjoint_openCell_of_ne (by simp [hne]))
              (dmap_mem_openCell G ht₁0 ht₁1) (hpval.symm ▸ dmap_mem_openCell G ht₂0 ht₂1)
          cases d₁ with | mk e₁ b₁ => cases d₂ with | mk e₂ b₂ =>
          dsimp only at hde; subst hde
          have hcoord : dcoord b₁ t₁ = dcoord b₂ t₂ := by
            have h1' := (map (C := G) 1 e₁).left_inv (by
              rw [source_eq, Metric.mem_ball, dist_zero_right, Pi.norm_def]
              have hsup : Finset.univ.sup (fun _ : Fin 1 => ‖dcoord b₁ t₁‖₊) = ‖dcoord b₁ t₁‖₊ := by simp [Finset.univ_unique, Fin.default_eq_zero]
              rw [hsup]; simpa [Real.norm_eq_abs] using dcoord_mem_Ioo ht₁0 ht₁1)
            have h2' := (map (C := G) 1 e₁).left_inv (by
              rw [source_eq, Metric.mem_ball, dist_zero_right, Pi.norm_def]
              have hsup : Finset.univ.sup (fun _ : Fin 1 => ‖dcoord b₂ t₂‖₊) = ‖dcoord b₂ t₂‖₊ := by simp [Finset.univ_unique, Fin.default_eq_zero]
              rw [hsup]; simpa [Real.norm_eq_abs] using dcoord_mem_Ioo ht₂0 ht₂1)
            have hfeq : (fun _ : Fin 1 => dcoord b₁ t₁) = (fun _ : Fin 1 => dcoord b₂ t₂) := by
              rw [← h1', ← h2']; exact congrArg (map (C := G) 1 e₁).symm hpval
            exact congrFun hfeq 0
          cases b₁ <;> cases b₂ <;> simp [dcoord] at hcoord
          · have ht_eq : t₁ = t₂ := by linarith
            subst ht_eq; rfl
          · linarith
          · linarith
          · have ht_eq : t₁ = t₂ := by linarith
            subst ht_eq; rfl
    choose liftStar hlift_dist hlift_proj using hlift_ex
    -- Assemble `IsEvenlyCovered` with fiber `FIdx`!
    refine @IsEvenlyCovered.to_isEvenlyCovered_preimage _ _ _ _ _ FIdx _ _ ⟨inferInstance, U, hyU, hUopen,
      hUopen.preimage (continuous_treeProj G hfin1), ?_⟩
    let toF : (treeProj G (v₀ := v₀) ⁻¹' U) → U × FIdx := fun a =>
      (⟨treeProj G a.1, a.2⟩, Classical.choose ((hpre_iff a.1).mp a.2))
    let invF : U × FIdx → (treeProj G (v₀ := v₀) ⁻¹' U) := fun zw =>
      ⟨liftStar zw.1 zw.2, (hpre_iff _).mpr ⟨zw.2, hlift_dist zw.1 zw.2⟩⟩
    have hto_cont : Continuous toF := by
      refine Continuous.prodMk (Continuous.subtype_mk ((continuous_treeProj G hfin1).comp continuous_subtype_val) _) ?_
      rw [continuous_discrete_rng]
      intro w
      have heq : (fun a : treeProj G (v₀ := v₀) ⁻¹' U => (toF a).2) ⁻¹' {w} =
          Subtype.val ⁻¹' Metric.ball (treeVertex G w.1 w.2.1) (1 / 4) := by
        ext a; simp only [toF, Set.mem_preimage, Set.mem_singleton_iff, Metric.mem_ball]
        constructor
        · intro h; rw [← h]; exact Classical.choose_spec ((hpre_iff a.1).mp a.2)
        · intro h; exact huniq_w a.1 _ w (Classical.choose_spec ((hpre_iff a.1).mp a.2)) h
      rw [heq]
      exact Metric.isOpen_ball.preimage continuous_subtype_val
    have hinv_cont : Continuous invF := by
      rw [continuous_iff_continuousAt]
      rintro ⟨z, w⟩
      -- Since `FIdx` is discrete, it suffices to show `z' ↦ liftStar z' w` is continuous at `z`!
      have hconst_w : ∀ᶠ p : U × FIdx in nhds (z, w), p.2 = w := by
        have hopen : IsOpen ({p : U × FIdx | p.2 = w}) :=
          (isOpen_discrete {w}).preimage continuous_snd
        exact hopen.mem_nhds rfl
      have h1 : ContinuousAt (fun z' : U => liftStar z' w) z := by
        rw [Metric.continuousAt_iff']
        intro ε hε
        let ε' := min ε (1 / 4)
        have hε'0 : 0 < ε' := lt_min hε (by norm_num)
        have hε'le : ε' ≤ 1 / 4 := min_le_right _ _
        by_cases hz0 : z.1.1 = map (C := G) 0 j ![]
        · -- At the center vertex `map 0 j ![]`, `liftStar z w = treeVertex w` and `liftStar z' w ∈ ball (treeVertex w) ε'` iff `z' ∈ openStar ε' j`!
          have hwv : (treeProj G (treeVertex G w.1 w.2.1)).1 = map (C := G) 0 j ![] := by
            rw [treeProj_vertex, w.2.2]
          have hlw : liftStar z w = treeVertex G w.1 w.2.1 :=
            hinj_ball w _ _ (hlift_dist z w) (by simp) (by rw [hlift_proj]; exact Subtype.ext (hz0.trans hwv.symm))
          rw [hlw]
          let V : Set U := {z' : U | z'.1.1 ∈ openStar G ε' j}
          have hVopen : IsOpen V := (isOpen_openStar_subtype G hno2 j hε'0 hε'le).preimage continuous_subtype_val
          have hzV : z ∈ V := ⟨z.1.2, Or.inl hz0⟩
          refine Filter.mem_of_superset (hVopen.mem_nhds hzV) fun z' hz'V => ?_
          have hlt' : dist (liftStar z' w) (treeVertex G w.1 w.2.1) < ε' := by
            have hd := hlift_dist z' w
            rw [mem_ball_vertex_iff G w.2.1 (by norm_num) le_rfl] at hd
            rcases hd with heq | ⟨d, w', hw', t, ht0, ht1, hw_eq, heq, h1t⟩ | ⟨d, hw', t, ht0, ht1, heq, ht⟩
            · rw [heq]; simpa using hε'0
            · have hw_dist : dist (liftStar z' w) (treeVertex G w.1 w.2.1) = 1 - t := by
                rw [heq]; rcases w with ⟨wval, hw, hwe⟩; dsimp only at hw_eq; subst hw_eq
                exact treeDist_edge_child G d w' hw' ht0 ht1.le
              rw [hw_dist]
              have hp := congrArg Subtype.val (hlift_proj z' w)
              rw [heq] at hp
              change dmap G d t = z'.1.1 at hp
              rcases hz'V with ⟨_, h0 | ⟨e, hes, u, hu1, hu2, hm⟩ | ⟨e, het, u, hu1, hu2, hm⟩⟩
              · exfalso; rw [h0] at hp
                exact Set.disjoint_left.mp (disjoint_openCell_of_ne (by simp))
                  (show map (C := G) 0 j ![] ∈ openCell (C := G) 0 j by rw [openCell_zero_eq_singleton]; rfl)
                  (hp ▸ dmap_mem_openCell G ht0 ht1)
              · have hub : u ∈ Metric.ball (0 : Fin 1 → ℝ) 1 := by
                  rw [Metric.mem_ball, dist_zero_right, Pi.norm_def]
                  have hsup : Finset.univ.sup (fun i : Fin 1 => ‖u i‖₊) = ‖u 0‖₊ := by simp [Finset.univ_unique, Fin.default_eq_zero]
                  rw [hsup]; simp only [coe_nnnorm, Real.norm_eq_abs, abs_lt]; constructor <;> linarith
                have hde : d.1 = e := by
                  by_contra hne; exact Set.disjoint_left.mp (disjoint_openCell_of_ne (by simp [hne]))
                    (dmap_mem_openCell G ht0 ht1) ⟨u, hub, hm.trans hp.symm⟩
                cases d with | mk e' b =>
                dsimp only at hde; subst hde
                have hcoord : dcoord b t = u 0 := by
                  have h1' := (map (C := G) 1 e').left_inv (by rw [source_eq]; exact hub)
                  have h2' := (map (C := G) 1 e').left_inv (by
                    rw [source_eq, Metric.mem_ball, dist_zero_right, Pi.norm_def]
                    have hsup : Finset.univ.sup (fun _ : Fin 1 => ‖dcoord b t‖₊) = ‖dcoord b t‖₊ := by simp [Finset.univ_unique, Fin.default_eq_zero]
                    rw [hsup]; simpa [Real.norm_eq_abs] using dcoord_mem_Ioo ht0 ht1)
                  have hfeq : (fun _ : Fin 1 => dcoord b t) = u := by
                    rw [← h2', ← h1']; exact congrArg (map (C := G) 1 e').symm (hp.trans hm.symm)
                  exact congrFun hfeq 0
                cases b <;> simp [dcoord] at hcoord <;> linarith
              · have hub : u ∈ Metric.ball (0 : Fin 1 → ℝ) 1 := by
                  rw [Metric.mem_ball, dist_zero_right, Pi.norm_def]
                  have hsup : Finset.univ.sup (fun i : Fin 1 => ‖u i‖₊) = ‖u 0‖₊ := by simp [Finset.univ_unique, Fin.default_eq_zero]
                  rw [hsup]; simp only [coe_nnnorm, Real.norm_eq_abs, abs_lt]; constructor <;> linarith
                have hde : d.1 = e := by
                  by_contra hne; exact Set.disjoint_left.mp (disjoint_openCell_of_ne (by simp [hne]))
                    (dmap_mem_openCell G ht0 ht1) ⟨u, hub, hm.trans hp.symm⟩
                cases d with | mk e' b =>
                dsimp only at hde; subst hde
                have hcoord : dcoord b t = u 0 := by
                  have h1' := (map (C := G) 1 e').left_inv (by rw [source_eq]; exact hub)
                  have h2' := (map (C := G) 1 e').left_inv (by
                    rw [source_eq, Metric.mem_ball, dist_zero_right, Pi.norm_def]
                    have hsup : Finset.univ.sup (fun _ : Fin 1 => ‖dcoord b t‖₊) = ‖dcoord b t‖₊ := by simp [Finset.univ_unique, Fin.default_eq_zero]
                    rw [hsup]; simpa [Real.norm_eq_abs] using dcoord_mem_Ioo ht0 ht1)
                  have hfeq : (fun _ : Fin 1 => dcoord b t) = u := by
                    rw [← h2', ← h1']; exact congrArg (map (C := G) 1 e').symm (hp.trans hm.symm)
                  exact congrFun hfeq 0
                cases b <;> simp [dcoord] at hcoord <;> linarith
            · rw [heq, treeDist_edge_parent]
              have hp := congrArg Subtype.val (hlift_proj z' w)
              rw [heq] at hp
              change dmap G d t = z'.1.1 at hp
              rcases hz'V with ⟨_, h0 | ⟨e, hes, u, hu1, hu2, hm⟩ | ⟨e, het, u, hu1, hu2, hm⟩⟩
              · exfalso; rw [h0] at hp
                exact Set.disjoint_left.mp (disjoint_openCell_of_ne (by simp))
                  (show map (C := G) 0 j ![] ∈ openCell (C := G) 0 j by rw [openCell_zero_eq_singleton]; rfl)
                  (hp ▸ dmap_mem_openCell G ht0 ht1)
              · have hub : u ∈ Metric.ball (0 : Fin 1 → ℝ) 1 := by
                  rw [Metric.mem_ball, dist_zero_right, Pi.norm_def]
                  have hsup : Finset.univ.sup (fun i : Fin 1 => ‖u i‖₊) = ‖u 0‖₊ := by simp [Finset.univ_unique, Fin.default_eq_zero]
                  rw [hsup]; simp only [coe_nnnorm, Real.norm_eq_abs, abs_lt]; constructor <;> linarith
                have hde : d.1 = e := by
                  by_contra hne; exact Set.disjoint_left.mp (disjoint_openCell_of_ne (by simp [hne]))
                    (dmap_mem_openCell G ht0 ht1) ⟨u, hub, hm.trans hp.symm⟩
                cases d with | mk e' b =>
                dsimp only at hde; subst hde
                have hcoord : dcoord b t = u 0 := by
                  have h1' := (map (C := G) 1 e').left_inv (by rw [source_eq]; exact hub)
                  have h2' := (map (C := G) 1 e').left_inv (by
                    rw [source_eq, Metric.mem_ball, dist_zero_right, Pi.norm_def]
                    have hsup : Finset.univ.sup (fun _ : Fin 1 => ‖dcoord b t‖₊) = ‖dcoord b t‖₊ := by simp [Finset.univ_unique, Fin.default_eq_zero]
                    rw [hsup]; simpa [Real.norm_eq_abs] using dcoord_mem_Ioo ht0 ht1)
                  have hfeq : (fun _ : Fin 1 => dcoord b t) = u := by
                    rw [← h2', ← h1']; exact congrArg (map (C := G) 1 e').symm (hp.trans hm.symm)
                  exact congrFun hfeq 0
                cases b <;> simp [dcoord] at hcoord <;> linarith
              · have hub : u ∈ Metric.ball (0 : Fin 1 → ℝ) 1 := by
                  rw [Metric.mem_ball, dist_zero_right, Pi.norm_def]
                  have hsup : Finset.univ.sup (fun i : Fin 1 => ‖u i‖₊) = ‖u 0‖₊ := by simp [Finset.univ_unique, Fin.default_eq_zero]
                  rw [hsup]; simp only [coe_nnnorm, Real.norm_eq_abs, abs_lt]; constructor <;> linarith
                have hde : d.1 = e := by
                  by_contra hne; exact Set.disjoint_left.mp (disjoint_openCell_of_ne (by simp [hne]))
                    (dmap_mem_openCell G ht0 ht1) ⟨u, hub, hm.trans hp.symm⟩
                cases d with | mk e' b =>
                dsimp only at hde; subst hde
                have hcoord : dcoord b t = u 0 := by
                  have h1' := (map (C := G) 1 e').left_inv (by rw [source_eq]; exact hub)
                  have h2' := (map (C := G) 1 e').left_inv (by
                    rw [source_eq, Metric.mem_ball, dist_zero_right, Pi.norm_def]
                    have hsup : Finset.univ.sup (fun _ : Fin 1 => ‖dcoord b t‖₊) = ‖dcoord b t‖₊ := by simp [Finset.univ_unique, Fin.default_eq_zero]
                    rw [hsup]; simpa [Real.norm_eq_abs] using dcoord_mem_Ioo ht0 ht1)
                  have hfeq : (fun _ : Fin 1 => dcoord b t) = u := by
                    rw [← h2', ← h1']; exact congrArg (map (C := G) 1 e').symm (hp.trans hm.symm)
                  exact congrFun hfeq 0
                cases b <;> simp [dcoord] at hcoord <;> linarith
          exact lt_of_lt_of_le hlt' (min_le_left _ _)
        · -- Away from the center vertex: `liftStar z w = edge d w' hw' t` with `0 < t < 1`, and `z ∈ openCell 1 d.1`!
          have hd := hlift_dist z w
          rw [mem_ball_vertex_iff G w.2.1 (by norm_num) le_rfl] at hd
          have hne_v : liftStar z w ≠ treeVertex G w.1 w.2.1 := fun h => by
            have hp := congrArg Subtype.val (hlift_proj z w)
            rw [h, treeProj_vertex, w.2.2] at hp
            exact hz0 hp.symm
          have hedge_cases : ∃ (d : DEd G) (w' : List (DEd G)) (hw' : IsRedWalk G v₀ (d :: w'))
              (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1),
              liftStar z w = TreePt.edge d w' hw' t ht0 ht1.le ∧
              (w.1 = d :: w' ∨ w' = w.1) := by
            rcases hd with heq | ⟨d, w', hw', t, ht0, ht1, hw_eq, heq, _⟩ | ⟨d, hw', t, ht0, ht1, heq, _⟩
            · exact absurd heq hne_v
            · exact ⟨d, w', hw', t, ht0, ht1, heq, Or.inl hw_eq⟩
            · exact ⟨d, w.1, hw', t, ht0, ht1, heq, Or.inr rfl⟩
          obtain ⟨d, w', hw', t, ht0, ht1, hlw, hrel⟩ := hedge_cases
          have hz_open : z.1.1 ∈ openCell (C := G) 1 d.1 := by
            have hp := congrArg Subtype.val (hlift_proj z w)
            rw [hlw] at hp
            exact hp ▸ dmap_mem_openCell G ht0 ht1
          let V_e : Set U := {z' : U | z'.1.1 ∈ openCell (C := G) 1 d.1}
          have hVe_open : IsOpen V_e := (isOpen_openCell_one_subtype G hno2 d.1).preimage continuous_subtype_val
          -- Continuity of `(map 1 d.1).symm` on `openCell 1 d.1`!
          have hcs : ContinuousOn (fun z' : U => (map (C := G) 1 d.1).symm z'.1.1) V_e :=
            (continuousOn_symm (C := G) 1 d.1).comp (continuous_subtype_val.comp continuous_subtype_val).continuousOn
              (fun z' hz' => by rw [← PartialEquiv.image_source_eq_target, source_eq]; exact hz')
          have hsymm_cont : ContinuousAt (fun z' : U => ((map (C := G) 1 d.1).symm z'.1.1) 0) z :=
            (continuous_apply 0).continuousAt.comp (hcs.continuousAt (hVe_open.mem_nhds hz_open))
          have hval_z : ((map (C := G) 1 d.1).symm z.1.1) 0 = dcoord d.2 t := by
            have hp := congrArg Subtype.val (hlift_proj z w)
            rw [hlw] at hp
            change map (C := G) 1 d.1 (fun _ => dcoord d.2 t) = z.1.1 at hp
            have hli := (map (C := G) 1 d.1).left_inv (by
              rw [source_eq, Metric.mem_ball, dist_zero_right, Pi.norm_def]
              have hsup : Finset.univ.sup (fun _ : Fin 1 => ‖dcoord d.2 t‖₊) = ‖dcoord d.2 t‖₊ := by simp [Finset.univ_unique, Fin.default_eq_zero]
              rw [hsup]; simpa [Real.norm_eq_abs] using dcoord_mem_Ioo ht0 ht1)
            exact congrFun (hp ▸ hli) 0
          let ρ := min (min ε (1 / 4 - dist (liftStar z w) (treeVertex G w.1 w.2.1))) (min t (1 - t))
          have hρpos : 0 < ρ := lt_min (lt_min hε (sub_pos.mpr (hlift_dist z w))) (lt_min ht0 (sub_pos.mpr ht1))
          have hnhds1 : ∀ᶠ z' : U in nhds z, |((map (C := G) 1 d.1).symm z'.1.1) 0 - dcoord d.2 t| < 2 * ρ := by
            simpa [Real.dist_eq, hval_z] using (Metric.tendsto_nhds.mp hsymm_cont.tendsto (2 * ρ) (by linarith))
          filter_upwards [hVe_open.mem_nhds hz_open, hnhds1] with z' hz'open hz'close
          let u0 := ((map (C := G) 1 d.1).symm z'.1.1) 0
          let t' : ℝ := if d.2 then (1 - u0) / 2 else (u0 + 1) / 2
          have hdt : |t' - t| < ρ := by
            have hcalc : |t' - t| = |u0 - dcoord d.2 t| / 2 := by
              dsimp only [t', dcoord]
              cases d.2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
              · rw [show (u0 + 1) / 2 - t = (u0 - (2 * t - 1)) / 2 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              · rw [show (1 - u0) / 2 - t = -(u0 - (1 - 2 * t)) / 2 by ring, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            rw [hcalc]; linarith
          have hρ_le_t : ρ ≤ t := (min_le_right _ _).trans (min_le_left t (1 - t))
          have hρ_le_1t : ρ ≤ 1 - t := (min_le_right _ _).trans (min_le_right t (1 - t))
          have ht'0 : 0 < t' := by linarith [(abs_lt.mp hdt).1]
          have ht'1 : t' < 1 := by linarith [(abs_lt.mp hdt).2]
          let a' := TreePt.edge d w' hw' t' ht'0 ht'1.le
          have hda' : dist a' (liftStar z w) < ρ := by
            rw [hlw]; simpa [a', treeDist_edge_same] using hdt
          have ha'_ball : dist a' (treeVertex G w.1 w.2.1) < 1 / 4 := by
            have htr := dist_triangle a' (liftStar z w) (treeVertex G w.1 w.2.1)
            have hle : ρ ≤ 1 / 4 - dist (liftStar z w) (treeVertex G w.1 w.2.1) :=
              (min_le_left _ _).trans (min_le_right ε _)
            linarith
          have ha'_proj : treeProj G a' = z'.1 := by
            apply Subtype.ext
            change map (C := G) 1 d.1 (fun _ => dcoord d.2 t') = z'.1.1
            have htar : z'.1.1 ∈ (map (C := G) 1 d.1).target := by
              rw [← PartialEquiv.image_source_eq_target, source_eq]; exact hz'open
            have hfeq : (fun _ : Fin 1 => dcoord d.2 t') = (map (C := G) 1 d.1).symm z'.1.1 := by
              ext i; rw [Subsingleton.elim i (0 : Fin 1)]
              dsimp only [t', dcoord, u0]
              cases d.2 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
            rw [hfeq]
            exact (map (C := G) 1 d.1).right_inv htar
          have hlw' : liftStar z' w = a' :=
            hinj_ball w _ _ (hlift_dist z' w) ha'_ball (by rw [hlift_proj, ha'_proj])
          rw [hlw']
          exact lt_of_lt_of_le hda' ((min_le_left _ _).trans (min_le_left _ _))
      -- Combine `h1` with `hconst_w`!
      have h2 : ContinuousAt (fun p : U × FIdx => invF (p.1, w)) (z, w) := by
        rw [ContinuousAt]
        refine tendsto_subtype_rng.mpr ?_
        exact h1.tendsto.comp (continuous_fst.continuousAt (x := (z, w))).tendsto
      refine h2.congr ?_
      filter_upwards [hconst_w] with p hp
      show invF (p.1, w) = invF (p.1, p.2); rw [hp]
    refine ⟨{
      toFun := toF
      invFun := invF
      left_inv := fun a => Subtype.ext (hinj_ball (Classical.choose ((hpre_iff a.1).mp a.2)) _ _
        (hlift_dist _ _) (Classical.choose_spec ((hpre_iff a.1).mp a.2)) (hlift_proj _ _))
      right_inv := fun ⟨z, w⟩ => Prod.ext (Subtype.ext (hlift_proj z w))
        (huniq_w _ _ w (Classical.choose_spec ((hpre_iff (invF (z, w)).1).mp (invF (z, w)).2)) (hlift_dist z w))
      continuous_toFun := hto_cont
      continuous_invFun := hinv_cont
    }, fun _ => rfl⟩
  | succ k =>
    cases k with
    | zero =>
      -- Open 1-cell `j : cell G 1`: evenly covered over `U = {z : G | z.1 ∈ openCell 1 j}`!
    let U : Set G := {z : G | z.1 ∈ openCell (C := G) 1 j}
    have hyU : y ∈ U := hyj
    have hUopen : IsOpen U := isOpen_openCell_one_subtype G hno2 j
    let FIdx := {dw : DEd G × List (DEd G) // dw.1.1 = j ∧ IsRedWalk G v₀ (dw.1 :: dw.2)}
    letI : TopologicalSpace FIdx := ⊥
    haveI : DiscreteTopology FIdx := ⟨rfl⟩
    have hpre_ex : ∀ a : TreePt G v₀, treeProj G a ∈ U →
        ∃ (dw : FIdx) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1),
          a = TreePt.edge dw.1.1 dw.1.2 dw.2.2 t ht0 ht1.le := by
      intro a haU
      cases a with
      | root =>
        exfalso
        exact Set.disjoint_left.mp (disjoint_openCell_of_ne (by simp))
          (show map (C := G) 0 v₀ ![] ∈ openCell (C := G) 0 v₀ by rw [openCell_zero_eq_singleton]; rfl) haU
      | edge d w hw t ht0 ht1 =>
        have ht_lt1 : t < 1 := by
          by_contra hge
          have ht_eq1 : t = 1 := le_antisymm ht1 (not_lt.mp hge)
          subst ht_eq1
          change dmap G d 1 ∈ openCell (C := G) 1 j at haU
          rw [dmap_one] at haU
          exact Set.disjoint_left.mp (disjoint_openCell_of_ne (by simp))
            (show map (C := G) 0 (dtgt G d) ![] ∈ openCell (C := G) 0 (dtgt G d) by rw [openCell_zero_eq_singleton]; rfl) haU
        have hdj : d.1 = j := by
          by_contra hne
          exact Set.disjoint_left.mp (disjoint_openCell_of_ne (by simp [hne]))
            (dmap_mem_openCell G ht0 ht_lt1) haU
        exact ⟨⟨(d, w), hdj, hw⟩, t, ht0, ht_lt1, rfl⟩
    let toF : (treeProj G (v₀ := v₀) ⁻¹' U) → U × FIdx := fun a =>
      (⟨treeProj G a.1, a.2⟩, Classical.choose (hpre_ex a.1 a.2))
    let invCoord : U → ℝ := fun z => ((map (C := G) 1 j).symm z.1.1) 0
    have hinvCoord_Ioo : ∀ z : U, -1 < invCoord z ∧ invCoord z < 1 := fun z => by
      have htar : z.1.1 ∈ (map (C := G) 1 j).target := by
        rw [← PartialEquiv.image_source_eq_target, source_eq]; exact z.2
      have hsrc : (map (C := G) 1 j).symm z.1.1 ∈ Metric.ball (0 : Fin 1 → ℝ) 1 := by
        rw [← source_eq (C := G) 1 j]; exact (map (C := G) 1 j).map_target htar
      rw [Metric.mem_ball, dist_zero_right, Pi.norm_def] at hsrc
      have hsup : Finset.univ.sup (fun i : Fin 1 => ‖((map (C := G) 1 j).symm z.1.1) i‖₊) =
          ‖invCoord z‖₊ := by simp [invCoord, Finset.univ_unique, Fin.default_eq_zero]
      rw [hsup] at hsrc
      exact abs_lt.mp (by simpa [Real.norm_eq_abs] using hsrc)
    let invT : U × FIdx → ℝ := fun p =>
      if p.2.1.1.2 then (1 - invCoord p.1) / 2 else (invCoord p.1 + 1) / 2
    have hinvT_Ioo : ∀ p : U × FIdx, 0 < invT p ∧ invT p < 1 := fun p => by
      have ⟨h1, h2⟩ := hinvCoord_Ioo p.1
      dsimp only [invT]; split_ifs <;> constructor <;> linarith
    let invF : U × FIdx → (treeProj G (v₀ := v₀) ⁻¹' U) := fun p =>
      ⟨TreePt.edge p.2.1.1 p.2.1.2 p.2.2.2 (invT p) (hinvT_Ioo p).1 (hinvT_Ioo p).2.le, by
        have h := dmap_mem_openCell G (d := p.2.1.1) (hinvT_Ioo p).1 (hinvT_Ioo p).2
        rwa [p.2.2.1] at h⟩
    have hto_cont : Continuous toF := by
      refine Continuous.prodMk (Continuous.subtype_mk ((continuous_treeProj G hfin1).comp continuous_subtype_val) _) ?_
      rw [continuous_discrete_rng]
      intro dw
      rw [Metric.isOpen_iff]
      intro a ha
      obtain ⟨dw', t, ht0, ht1, ha_eq⟩ := hpre_ex a.1 a.2
      have hdw_eq : dw' = dw := by
        have hch := Classical.choose_spec (hpre_ex a.1 a.2)
        obtain ⟨t', ht'0, ht'1, ha_eq'⟩ := hch
        have h1 : Classical.choose (hpre_ex a.1 a.2) = dw := ha
        rw [h1] at ha_eq'
        have h2 := ha_eq.symm.trans ha_eq'
        injection h2 with h1' h2'
        exact Subtype.ext (Prod.ext h1' h2')
      subst hdw_eq
      refine ⟨min t (1 - t), lt_min ht0 (sub_pos.mpr ht1), fun a' ha' => ?_⟩
      change Classical.choose (hpre_ex a'.1 a'.2) = dw'
      obtain ⟨t', ht'0, ht'1, ha'_eq⟩ := Classical.choose_spec (hpre_ex a'.1 a'.2)
      set dw'' := Classical.choose (hpre_ex a'.1 a'.2)
      have hcoord_lt : |embed G a'.1 (dw'.1.1 :: dw'.1.2) - t| < min t (1 - t) := by
        have h1 := abs_apply_le_l1Norm (embed G a'.1 - embed G a.1) (dw'.1.1 :: dw'.1.2)
        rw [ha_eq] at h1
        simp only [Finsupp.coe_sub, Pi.sub_apply, embed_edge_apply, ↓reduceIte] at h1
        rw [Metric.mem_ball, Subtype.dist_eq, treeDist_eq, ha_eq] at ha'
        exact lt_of_le_of_lt h1 ha'
      have hpos : 0 < embed G a'.1 (dw'.1.1 :: dw'.1.2) := by linarith [(abs_lt.mp hcoord_lt).1, min_le_left t (1 - t)]
      have hlt1 : embed G a'.1 (dw'.1.1 :: dw'.1.2) < 1 := by linarith [(abs_lt.mp hcoord_lt).2, min_le_right t (1 - t)]
      rw [ha'_eq, embed_edge_apply] at hpos hlt1
      split_ifs at hpos hlt1 with heq _
      · have hpair : dw''.1 = dw'.1 := by
          have := List.cons.inj heq.symm; exact Prod.ext this.1 this.2
        exact Subtype.ext hpair
      · linarith
      · linarith
    have hinv_cont : Continuous invF := by
      have hinvCoord_cont : Continuous invCoord := by
        have hcs := continuousOn_symm (C := G) 1 j
        have htar : (map (C := G) 1 j).target = openCell (C := G) 1 j := by
          rw [openCell, ← source_eq (C := G) 1 j, PartialEquiv.image_source_eq_target]
        rw [htar] at hcs
        exact (continuous_apply 0).comp (hcs.comp_continuous (continuous_subtype_val.comp continuous_subtype_val) fun z => z.2)
      rw [continuous_iff_continuousAt]
      rintro ⟨z, dw⟩
      have hconst_dw : ∀ᶠ p : U × FIdx in nhds (z, dw), p.2 = dw :=
        ((isOpen_discrete {dw}).preimage continuous_snd).mem_nhds rfl
      have h1 : ContinuousAt (fun z' : U => invF (z', dw)) z := by
        rw [ContinuousAt]
        refine tendsto_subtype_rng.mpr (Metric.tendsto_nhds.mpr fun ε hε => ?_)
        have ht_cont : Continuous (fun z' : U => invT (z', dw)) := by
          dsimp only [invT]
          split_ifs
          · exact (continuous_const.sub hinvCoord_cont).div_const 2
          · exact (hinvCoord_cont.add continuous_const).div_const 2
        have hpre := Metric.tendsto_nhds.mp (ht_cont.continuousAt (x := z)).tendsto ε hε
        filter_upwards [hpre] with z' hz'
        change dist (TreePt.edge dw.1.1 dw.1.2 dw.2.2 (invT (z', dw)) _ _)
          (TreePt.edge dw.1.1 dw.1.2 dw.2.2 (invT (z, dw)) _ _) < ε
        rw [treeDist_edge_same]
        simpa [Real.dist_eq] using hz'
      refine (h1.comp (continuous_fst.continuousAt (x := (z, dw)))).congr ?_
      filter_upwards [hconst_dw] with p hp
      show invF (p.1, dw) = invF (p.1, p.2); rw [hp]
    refine @IsEvenlyCovered.to_isEvenlyCovered_preimage _ _ _ _ _ FIdx _ _ ⟨inferInstance, U, hyU, hUopen,
      hUopen.preimage (continuous_treeProj G hfin1), ?_⟩
    refine ⟨{
      toFun := toF
      invFun := invF
      left_inv := fun a => by
        apply Subtype.ext
        dsimp only [toF, invF]
        generalize hdw_def : Classical.choose (hpre_ex a.1 a.2) = dw
        have hspec := Classical.choose_spec (hpre_ex a.1 a.2)
        rw [hdw_def] at hspec
        obtain ⟨t, ht0, ht1, ha_eq⟩ := hspec
        change TreePt.edge dw.1.1 dw.1.2 dw.2.2 (invT (⟨treeProj G a.1, a.2⟩, dw)) _ _ = a.1
        have ht_eq : invT (⟨treeProj G a.1, a.2⟩, dw) = t := by
          have hcoord : invCoord ⟨treeProj G a.1, a.2⟩ = dcoord dw.1.1.2 t := by
            dsimp only [invCoord]
            rw [ha_eq]
            change ((map (C := G) 1 j).symm (map (C := G) 1 dw.1.1.1 (fun _ => dcoord dw.1.1.2 t))) 0 = _
            rcases dw with ⟨⟨⟨e, b⟩, w⟩, hdj, hw⟩
            dsimp only at hdj ⊢
            subst hdj
            have hli := (map (C := G) 1 e).left_inv (by
              rw [source_eq, Metric.mem_ball, dist_zero_right, Pi.norm_def]
              have hsup : Finset.univ.sup (fun _ : Fin 1 => ‖dcoord b t‖₊) = ‖dcoord b t‖₊ := by simp [Finset.univ_unique, Fin.default_eq_zero]
              rw [hsup]; simpa [Real.norm_eq_abs] using dcoord_mem_Ioo ht0 ht1)
            exact congrFun hli 0
          dsimp only [invT]
          rw [hcoord]
          cases dw.1.1.2 <;> simp only [dcoord, Bool.false_eq_true, ↓reduceIte] <;> ring
        have hstep : TreePt.edge dw.1.1 dw.1.2 dw.2.2 (invT (⟨treeProj G a.1, a.2⟩, dw))
            (hinvT_Ioo (⟨treeProj G a.1, a.2⟩, dw)).1 (hinvT_Ioo (⟨treeProj G a.1, a.2⟩, dw)).2.le =
            TreePt.edge dw.1.1 dw.1.2 dw.2.2 t ht0 ht1.le := by congr 1
        exact hstep.trans ha_eq.symm
      right_inv := fun ⟨z, dw⟩ => by
        refine Prod.ext (Subtype.ext (Subtype.ext ?_)) ?_
        · change dmap G dw.1.1 (invT (z, dw)) = z.1.1
          have htar : z.1.1 ∈ (map (C := G) 1 j).target := by
            rw [← PartialEquiv.image_source_eq_target, source_eq]; exact z.2
          have hdj := dw.2.1
          cases dw with | mk pair prop =>
          cases pair with | mk d w =>
          cases d with | mk e b =>
          dsimp only at hdj; subst hdj
          change map (C := G) 1 e (fun _ => dcoord b (if b then (1 - invCoord z) / 2 else (invCoord z + 1) / 2)) = z.1.1
          have hfeq : (fun _ : Fin 1 => dcoord b (if b then (1 - invCoord z) / 2 else (invCoord z + 1) / 2)) =
              (map (C := G) 1 e).symm z.1.1 := by
            ext i; rw [Subsingleton.elim i (0 : Fin 1)]
            cases b <;> simp only [dcoord, invCoord, Bool.false_eq_true, ↓reduceIte] <;> ring
          rw [hfeq]
          exact (map (C := G) 1 e).right_inv htar
        · change Classical.choose (hpre_ex (invF (z, dw)).1 (invF (z, dw)).2) = dw
          obtain ⟨t, ht0, ht1, heq⟩ := Classical.choose_spec (hpre_ex (invF (z, dw)).1 (invF (z, dw)).2)
          dsimp only [invF] at heq
          injection heq with h1 h2
          exact Subtype.ext (Prod.ext h1.symm h2.symm)
      continuous_toFun := hto_cont
      continuous_invFun := hinv_cont
    }, fun _ => rfl⟩
    | succ m => exact (hno2 (m + 2) (by omega)).elim j

private lemma exists_lift_treeProj
    (hfin0 : _root_.Finite (cell G 0)) (hfin1 : _root_.Finite (cell G 1))
    (hno2 : ∀ k ≥ 2, IsEmpty (cell G k))
    (hconn : IsConnected G) (v₀ : cell G 0) (y : G) :
    ∃ a : TreePt G v₀, treeProj G a = y := by
  have hy_open : ∃ k : ℕ, ∃ j : cell G k, y.1 ∈ openCell (C := G) k j := by
    have hyG : y.1 ∈ ⋃ n, ⋃ j, openCell (C := G) n j := by
      rw [CWComplex.iUnion_openCell_eq_complex]; exact y.2
    simpa [Set.mem_iUnion] using hyG
  obtain ⟨k, j, hyj⟩ := hy_open
  cases k with
  | zero =>
    rw [openCell_zero_eq_singleton] at hyj
    obtain ⟨w, hw, hwe⟩ := exists_redWalk_of_isConnected G hfin0 hfin1 hno2 hconn v₀ j
    exact ⟨treeVertex G w hw, Subtype.ext (by rw [treeProj_vertex, hwe, hyj])⟩
  | succ k =>
    cases k with
    | zero =>
      obtain ⟨u, hub, hmu⟩ := hyj
      have hu_abs : |u 0| < 1 := by
        rw [Metric.mem_ball, dist_zero_right, Pi.norm_def] at hub
        have hsup : Finset.univ.sup (fun i : Fin 1 => ‖u i‖₊) = ‖u 0‖₊ := by simp [Finset.univ_unique, Fin.default_eq_zero]
        rw [hsup] at hub; simpa [Real.norm_eq_abs] using hub
      have ⟨hu_gt, hu_lt⟩ := abs_lt.mp hu_abs
      obtain ⟨w, hw, hwe⟩ := exists_redWalk_of_isConnected G hfin0 hfin1 hno2 hconn v₀ (edgeSrc G j)
      by_cases hb : w.head? = some (j, true)
      · cases w with
        | nil => simp at hb
        | cons d w' =>
          simp only [List.head?_cons, Option.some.injEq] at hb; subst hb
          let t : ℝ := (1 - u 0) / 2
          refine ⟨TreePt.edge (j, true) w' hw t (by dsimp only [t]; linarith) (by dsimp only [t]; linarith), Subtype.ext ?_⟩
          change map (C := G) 1 j (fun _ => 1 - 2 * ((1 - u 0) / 2)) = y.1
          have hu' : (fun _ : Fin 1 => 1 - 2 * ((1 - u 0) / 2)) = u := by
            ext i; rw [Subsingleton.elim i (0 : Fin 1)]; ring
          rw [hu', hmu]
      · let t : ℝ := (u 0 + 1) / 2
        have hw' : IsRedWalk G v₀ ((j, false) :: w) :=
          IsRedWalk.cons (j, false) w hw (by simp [dsrc, hwe]) (by simpa [drev] using hb)
        refine ⟨TreePt.edge (j, false) w hw' t (by dsimp only [t]; linarith) (by dsimp only [t]; linarith), Subtype.ext ?_⟩
        change map (C := G) 1 j (fun _ => 2 * ((u 0 + 1) / 2) - 1) = y.1
        have hu' : (fun _ : Fin 1 => 2 * ((u 0 + 1) / 2) - 1) = u := by
          ext i; rw [Subsingleton.elim i (0 : Fin 1)]; ring
        rw [hu', hmu]
    | succ m => exact (hno2 (m + 2) (by omega)).elim j

private lemma subsingleton_pi_finite_oneDim
    (hfin0 : _root_.Finite (cell G 0)) (hfin1 : _root_.Finite (cell G 1))
    (hno2 : ∀ k ≥ 2, IsEmpty (cell G k)) (hconn : IsConnected G)
    {n : ℕ} (hn : 2 ≤ n) (y₀ : G) :
    Subsingleton (π_ n G y₀) := by
  -- Pick a base vertex `v₀ : cell G 0` (exists since `G` is nonempty and 1-dim)
  have hex_v₀ : Nonempty (cell G 0) := by
    have hy : y₀.1 ∈ ⋃ n, ⋃ j, closedCell (C := G) n j := by
      rw [CWComplex.union]; exact y₀.2
    simp only [Set.mem_iUnion] at hy
    obtain ⟨k, j, _⟩ := hy
    cases k with
    | zero => exact ⟨j⟩
    | succ k =>
      cases k with
      | zero => exact ⟨edgeSrc G j⟩
      | succ m => exact (hno2 (m + 2) (by omega)).elim j
  obtain ⟨v₀⟩ := hex_v₀
  obtain ⟨x₀, hx₀⟩ := exists_lift_treeProj G hfin0 hfin1 hno2 hconn v₀ y₀
  let H : C(I × TreePt G v₀, TreePt G v₀) :=
    ⟨treeContractFun G, continuous_treeContractFun G⟩
  exact subsingleton_pi_of_covering_contractible
    (isCoveringMap_treeProj G hfin1 hno2) H TreePt.root
    (treeContractFun_zero G) (treeContractFun_one G) hn hx₀

end TreeCover

/- ### Case B: `E` Contains No 2-Cells (`E` is a 1-Dimensional CW Complex) -/

private lemma caseB_one_dimensional {X : Type} [TopologicalSpace X] [T2Space X]
    (E : Set X) [CWComplex E] (hno2 : ∀ k ≥ 2, IsEmpty (cell E k)) :
    ∀ n ≥ 2, ∀ x : E, Subsingleton (π_ n E x) := by
  intro n hn x
  have hnull : ∀ f : Ω^ (Fin n) E x, GenLoop.Homotopic f GenLoop.const := by
    intro f
    let K : Set X := Subtype.val '' Set.range f.1
    have hKE : K ⊆ E := by rintro _ ⟨y, _, rfl⟩; exact y.2
    have hKc : IsCompact K :=
      (isCompact_range f.1.continuous).image continuous_subtype_val
    haveI : ContractibleSpace (I^(Fin n)) := contractibleSpace_cube n
    haveI : ConnectedSpace (I^(Fin n)) := inferInstance
    have hKconn : IsConnected K :=
      ⟨⟨x.1, ⟨x, ⟨0, f.2 0 ⟨⟨0, by omega⟩, Or.inl rfl⟩⟩, rfl⟩⟩,
        (isPreconnected_range f.1.continuous).image Subtype.val continuous_subtype_val.continuousOn⟩
    obtain ⟨G, hKG, hGconn, hfin0, hfin1, hGno2⟩ :=
      exists_finite_subcomplex_oneDim hno2 hKE hKc hKconn
    have hxG : x.1 ∈ (G : Set X) := hKG ⟨x, ⟨0, f.2 0 ⟨⟨0, by omega⟩, Or.inl rfl⟩⟩, rfl⟩
    let xG : (G : Set X) := ⟨x.1, hxG⟩
    let fG : Ω^ (Fin n) (G : Set X) xG :=
      ⟨⟨fun t => ⟨(f t).1, hKG ⟨f t, ⟨t, rfl⟩, rfl⟩⟩,
        Continuous.subtype_mk (continuous_subtype_val.comp f.1.continuous) _⟩,
        fun t ht => Subtype.ext (show (f t).1 = x.1 from congrArg Subtype.val (f.2 t ht))⟩
    have hsubG : Subsingleton (π_ n (G : Set X) xG) :=
      subsingleton_pi_finite_oneDim (G : Set X) hfin0 hfin1 hGno2 hGconn hn xG
    have hq : (⟦fG⟧ : π_ n (G : Set X) xG) = ⟦GenLoop.const⟧ := @Subsingleton.elim (π_ n (G : Set X) xG) hsubG _ _
    obtain ⟨H⟩ := Quotient.exact hq
    refine ⟨{
      toFun := fun p => ⟨(H p).1, G.subset_complex (H p).2⟩
      continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp H.continuous) _
      map_zero_left := fun t => Subtype.ext (show (H (0, t)).1 = (f t).1 from congrArg Subtype.val (H.apply_zero t))
      map_one_left := fun t => Subtype.ext (show (H (1, t)).1 = x.1 from congrArg Subtype.val (H.apply_one t))
      prop' := fun s t ht => Subtype.ext (show (H (s, t)).1 = (f t).1 from congrArg Subtype.val (H.prop' s t ht))
    }⟩
  refine ⟨fun q₁ q₂ => Quotient.inductionOn₂ q₁ q₂ fun f₁ f₂ => Quotient.sound ?_⟩
  exact (hnull f₁).trans (hnull f₂).symm

end WhiteheadH1

open Topology RelCWComplex in
theorem OMA.solution : OMA.R_wp_whitehead_conjecture_R1.H1 := by
  intro X _ _ C _ hsub2 hskel2 hasph E _ _ hconn
  by_cases h2in : ∃ j₂ : cell C 2, j₂ ∈ E.I 2
  · exact WhiteheadH1.caseA_contains_two_cell C hsub2 hskel2 hasph E hconn h2in
  · have hno2 : ∀ k ≥ 2, IsEmpty (cell (E : Set X) k) := by
      intro k hk
      by_cases hk2 : k = 2
      · subst hk2
        exact ⟨fun j => h2in ⟨j.1, j.2⟩⟩
      · have hemp := WhiteheadH1.isEmpty_cell_of_skeleton_eq hskel2 (by omega : 2 < k)
        exact ⟨fun j => hemp.elim j.1⟩
    exact WhiteheadH1.caseB_one_dimensional (E : Set X) hno2

