import OMAReductions.R_mo_314983_R2

/-!
Proof of `OMA.R_mo_314983_R2.H1`: every straight-line 1-plane drawing of a finite
graph on `Fin n` can be perturbed to a rational drawing in general position
(distinct first coordinates and no three collinear vertices) without creating any
new edge crossings, and then cleared of denominators to obtain an integral
placement `B : Fin n → Fin 2 → ℤ` satisfying `gen B` and `IsOnePlaneDrawing G (pos ∘ B)`.
-/

namespace OMA.P_mo_314983_R2_H1

open OMA.S_mo_314983

private def pos (a : Fin 2 → ℤ) : Plane :=
  WithLp.toLp 2 fun c => ((a c : ℚ) : ℝ)

private def posQ (a : Fin 2 → ℚ) : Plane :=
  WithLp.toLp 2 fun c => (a c : ℝ)

private def ori (a b c : Fin 2 → ℤ) : ℚ :=
  ((b 0 : ℚ) - a 0) * ((c 1 : ℚ) - a 1) - ((b 1 : ℚ) - a 1) * ((c 0 : ℚ) - a 0)

private def oriQ (a b c : Fin 2 → ℚ) : ℚ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

private def gen {n : ℕ} (a : Fin n → Fin 2 → ℤ) : Prop :=
  (∀ i j, i ≠ j → (a i 0 : ℚ) ≠ a j 0) ∧
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ori (a i) (a j) (a k) ≠ 0

private def genQ {n : ℕ} (a : Fin n → Fin 2 → ℚ) : Prop :=
  (∀ i j, i ≠ j → a i 0 ≠ a j 0) ∧
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → oriQ (a i) (a j) (a k) ≠ 0

private lemma posQ_apply (a : Fin 2 → ℚ) (c : Fin 2) : posQ a c = (a c : ℝ) := rfl

private lemma oriQ_swap12 (a b c : Fin 2 → ℚ) : oriQ b a c = -oriQ a b c := by
  unfold oriQ; ring

private lemma oriQ_swap23 (a b c : Fin 2 → ℚ) : oriQ a c b = -oriQ a b c := by
  unfold oriQ; ring

private lemma exists_rat_Ioo_not_mem (a b : ℝ) (hab : a < b) (S : Finset ℚ) :
    ∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b ∧ q ∉ S := by
  classical
  induction S using Finset.induction_on generalizing b with
  | empty =>
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn hab
    exact ⟨q, h1, h2, by simp⟩
  | @insert x s _ ih =>
    by_cases hax : a < (x : ℝ)
    · by_cases hxb : (x : ℝ) < b
      · obtain ⟨q, hq1, hq2, hqs⟩ := ih (x : ℝ) hax
        refine ⟨q, hq1, lt_trans hq2 hxb, ?_⟩
        rw [Finset.mem_insert]
        rintro (rfl | h)
        · exact lt_irrefl _ hq2
        · exact hqs h
      · obtain ⟨q, hq1, hq2, hqs⟩ := ih b hab
        refine ⟨q, hq1, hq2, ?_⟩
        rw [Finset.mem_insert]
        rintro (rfl | h)
        · exact hxb hq2
        · exact hqs h
    · obtain ⟨q, hq1, hq2, hqs⟩ := ih b hab
      refine ⟨q, hq1, hq2, ?_⟩
      rw [Finset.mem_insert]
      rintro (rfl | h)
      · exact hax hq1
      · exact hqs h

private lemma dist_plane_le (u v : Plane) :
    dist u v ≤ |u 0 - v 0| + |u 1 - v 1| := by
  have hsq : dist u v ^ 2 ≤ (|u 0 - v 0| + |u 1 - v 1|) ^ 2 := by
    rw [EuclideanSpace.dist_eq]
    have hnn : 0 ≤ ∑ i : Fin 2, dist (u i) (v i) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [Real.sq_sqrt hnn, Fin.sum_univ_two]
    simp only [Real.dist_eq, sq_abs]
    have h0 : 0 ≤ |u 0 - v 0| * |u 1 - v 1| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    nlinarith [sq_abs (u 0 - v 0), sq_abs (u 1 - v 1)]
  have h1 : 0 ≤ dist u v := dist_nonneg
  have h2 : 0 ≤ |u 0 - v 0| + |u 1 - v 1| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  nlinarith

private lemma exists_rat_gen_approx :
    ∀ (n : ℕ) (p : Fin n → Plane) (ε : ℝ), 0 < ε →
      ∃ r : Fin n → Fin 2 → ℚ, genQ r ∧ ∀ i, dist (posQ (r i)) (p i) < ε := by
  classical
  intro n
  induction n with
  | zero =>
    intro p ε _
    exact ⟨fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩
  | succ m ih =>
    intro p ε hε
    obtain ⟨r₀, hgen₀, hdist₀⟩ := ih (fun i => p i.castSucc) ε hε
    let xs : Finset ℚ := Finset.univ.image (fun i : Fin m => r₀ i 0)
    obtain ⟨x, hx1, hx2, hxnot⟩ := exists_rat_Ioo_not_mem
      (p (Fin.last m) 0 - ε / 2) (p (Fin.last m) 0 + ε / 2) (by linarith) xs
    let badY : Finset ℚ :=
      (Finset.univ : Finset (Fin m × Fin m)).image fun ij =>
        r₀ ij.1 1 + (r₀ ij.2 1 - r₀ ij.1 1) * (x - r₀ ij.1 0) / (r₀ ij.2 0 - r₀ ij.1 0)
    obtain ⟨y, hy1, hy2, hynot⟩ := exists_rat_Ioo_not_mem
      (p (Fin.last m) 1 - ε / 2) (p (Fin.last m) 1 + ε / 2) (by linarith) badY
    let q : Fin 2 → ℚ := ![x, y]
    let r : Fin (m + 1) → Fin 2 → ℚ := Fin.snoc r₀ q
    have hx_ne : ∀ i : Fin m, r₀ i 0 ≠ x := by
      intro i heq
      exact hxnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq⟩)
    have hori_last : ∀ i j : Fin m, i ≠ j → oriQ (r₀ i) (r₀ j) q ≠ 0 := by
      intro i j hij hori0
      have hdx : r₀ j 0 - r₀ i 0 ≠ 0 := sub_ne_zero.mpr (hgen₀.1 j i (Ne.symm hij))
      have hy_eq : y = r₀ i 1 + (r₀ j 1 - r₀ i 1) * (x - r₀ i 0) / (r₀ j 0 - r₀ i 0) := by
        have h1 : (r₀ j 0 - r₀ i 0) * (y - r₀ i 1) = (r₀ j 1 - r₀ i 1) * (x - r₀ i 0) := by
          have : (r₀ j 0 - r₀ i 0) * (y - r₀ i 1) - (r₀ j 1 - r₀ i 1) * (x - r₀ i 0) = 0 := by
            simpa [oriQ, q] using hori0
          linarith
        field_simp [hdx]
        linarith
      exact hynot (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, hy_eq.symm⟩)
    refine ⟨r, ⟨?_, ?_⟩, ?_⟩
    · intro i j hij
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact absurd rfl hij
        | cast j' => simpa [r, q] using (hx_ne j').symm
      | cast i' =>
        induction j using Fin.lastCases with
        | last => simpa [r, q] using hx_ne i'
        | cast j' =>
          have hij' : i' ≠ j' := fun heq => hij (congrArg Fin.castSucc heq)
          simpa [r] using hgen₀.1 i' j' hij'
    · intro i j k hij hik hjk
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact absurd rfl hij
        | cast j' =>
          induction k using Fin.lastCases with
          | last => exact absurd rfl hik
          | cast k' =>
            have hne : j' ≠ k' := fun heq => hjk (congrArg Fin.castSucc heq)
            have h0 := hori_last j' k' hne
            have hperm : oriQ q (r₀ j') (r₀ k') = oriQ (r₀ j') (r₀ k') q := by
              unfold oriQ; ring
            simpa [r, hperm] using h0
      | cast i' =>
        induction j using Fin.lastCases with
        | last =>
          induction k using Fin.lastCases with
          | last => exact absurd rfl hjk
          | cast k' =>
            have hne : i' ≠ k' := fun heq => hik (congrArg Fin.castSucc heq)
            have h0 := hori_last i' k' hne
            have hperm : oriQ (r₀ i') q (r₀ k') = -oriQ (r₀ i') (r₀ k') q := oriQ_swap23 _ _ _
            simpa [r, hperm] using h0
        | cast j' =>
          induction k using Fin.lastCases with
          | last =>
            have hne : i' ≠ j' := fun heq => hij (congrArg Fin.castSucc heq)
            simpa [r] using hori_last i' j' hne
          | cast k' =>
            have h1 : i' ≠ j' := fun heq => hij (congrArg Fin.castSucc heq)
            have h2 : i' ≠ k' := fun heq => hik (congrArg Fin.castSucc heq)
            have h3 : j' ≠ k' := fun heq => hjk (congrArg Fin.castSucc heq)
            simpa [r] using hgen₀.2 i' j' k' h1 h2 h3
    · intro i
      induction i using Fin.lastCases with
      | last =>
        have hle := dist_plane_le (posQ q) (p (Fin.last m))
        have habsx : |(x : ℝ) - p (Fin.last m) 0| < ε / 2 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
        have habsy : |(y : ℝ) - p (Fin.last m) 1| < ε / 2 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
        have h0 : posQ q 0 = (x : ℝ) := rfl
        have h1 : posQ q 1 = (y : ℝ) := rfl
        rw [h0, h1] at hle
        simpa [r] using lt_of_le_of_lt hle (by linarith)
      | cast i' => simpa [r] using hdist₀ i'

private lemma injective_posQ_comp {n : ℕ} {r : Fin n → Fin 2 → ℚ} (hgen : genQ r) :
    Function.Injective (posQ ∘ r) := by
  intro i j hij
  by_contra hne
  have h0 : posQ (r i) 0 = posQ (r j) 0 := congrArg (fun v : Plane => v 0) hij
  simp only [posQ_apply] at h0
  exact hgen.1 i j hne (Rat.cast_injective h0)

private lemma disjoint_openSegment_range_Q {n : ℕ} {r : Fin n → Fin 2 → ℚ} (hgen : genQ r)
    {i j : Fin n} (hij : i ≠ j) :
    Disjoint (openSegment ℝ (posQ (r i)) (posQ (r j))) (Set.range (posQ ∘ r)) := by
  rw [Set.disjoint_left]
  rintro p hp ⟨k, rfl⟩
  rw [openSegment_eq_image] at hp
  rcases hp with ⟨s, ⟨hs0, hs1⟩, hq⟩
  have hx : (1 - s) * (r i 0 : ℝ) + s * (r j 0 : ℝ) = (r k 0 : ℝ) := by
    have := congrArg (fun v : Plane => v 0) hq
    simpa [posQ_apply] using this
  have hy : (1 - s) * (r i 1 : ℝ) + s * (r j 1 : ℝ) = (r k 1 : ℝ) := by
    have := congrArg (fun v : Plane => v 1) hq
    simpa [posQ_apply] using this
  by_cases hki : k = i
  · subst hki
    have hdiff : s * ((r j 0 : ℝ) - (r k 0 : ℝ)) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with hs | h0
    · linarith
    · exact hgen.1 k j hij (Rat.cast_injective (show (r k 0 : ℝ) = (r j 0 : ℝ) by linarith))
  · by_cases hkj : k = j
    · subst hkj
      have hdiff : (1 - s) * ((r i 0 : ℝ) - (r k 0 : ℝ)) = 0 := by linarith
      rcases mul_eq_zero.mp hdiff with hs | h0
      · linarith
      · exact hgen.1 i k hij (Rat.cast_injective (show (r i 0 : ℝ) = (r k 0 : ℝ) by linarith))
    · have hori_real : ((oriQ (r i) (r j) (r k) : ℚ) : ℝ) = 0 := by
        simp only [oriQ, Rat.cast_sub, Rat.cast_mul]
        linear_combination
          ((r j 0 : ℝ) - (r i 0 : ℝ)) * (-hy) +
          ((r j 1 : ℝ) - (r i 1 : ℝ)) * hx
      exact hgen.2 i j k hij (Ne.symm hki) (Ne.symm hkj) (Rat.cast_eq_zero.mp hori_real)

private lemma openSegment_disjoint_of_shared_left_Q {n : ℕ} {r : Fin n → Fin 2 → ℚ} (hgen : genQ r)
    {i j l : Fin n} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ¬ (openSegment ℝ (posQ (r i)) (posQ (r j)) ∩ openSegment ℝ (posQ (r i)) (posQ (r l))).Nonempty := by
  rintro ⟨p, hp1, hp2⟩
  rw [openSegment_eq_image] at hp1 hp2
  rcases hp1 with ⟨s, ⟨hs0, _⟩, rfl⟩
  rcases hp2 with ⟨t, ⟨_, _⟩, hq⟩
  have hx : (1 - t) * (r i 0 : ℝ) + t * (r l 0 : ℝ) =
      (1 - s) * (r i 0 : ℝ) + s * (r j 0 : ℝ) := by
    have := congrArg (fun v : Plane => v 0) hq
    simpa [posQ_apply] using this
  have hy : (1 - t) * (r i 1 : ℝ) + t * (r l 1 : ℝ) =
      (1 - s) * (r i 1 : ℝ) + s * (r j 1 : ℝ) := by
    have := congrArg (fun v : Plane => v 1) hq
    simpa [posQ_apply] using this
  have hmul : s * ((oriQ (r i) (r j) (r l) : ℚ) : ℝ) = 0 := by
    simp only [oriQ, Rat.cast_sub, Rat.cast_mul]
    linear_combination
      ((r l 1 : ℝ) - (r i 1 : ℝ)) * (-hx) +
      ((r l 0 : ℝ) - (r i 0 : ℝ)) * hy
  rcases mul_eq_zero.mp hmul with hs | hori
  · linarith
  · exact hgen.2 i j l hij hil hjl (Rat.cast_eq_zero.mp hori)

private lemma dist_plane_eq_sqrt (x y : Plane) :
    dist x y = Real.sqrt ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

private lemma exists_pos_dist_of_disjoint_segments {u₁ v₁ u₂ v₂ : Plane}
    (hdisj : Disjoint (segment ℝ u₁ v₁) (segment ℝ u₂ v₂)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ segment ℝ u₁ v₁, ∀ y ∈ segment ℝ u₂ v₂, δ ≤ dist x y := by
  let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  let dx (st : ℝ × ℝ) : ℝ :=
    ((1 - st.1) * u₁ 0 + st.1 * v₁ 0) - ((1 - st.2) * u₂ 0 + st.2 * v₂ 0)
  let dy (st : ℝ × ℝ) : ℝ :=
    ((1 - st.1) * u₁ 1 + st.1 * v₁ 1) - ((1 - st.2) * u₂ 1 + st.2 * v₂ 1)
  let f (st : ℝ × ℝ) : ℝ := dx st ^ 2 + dy st ^ 2
  have hcomp : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hne : S.Nonempty := ⟨(0, 0), ⟨le_refl 0, zero_le_one⟩, ⟨le_refl 0, zero_le_one⟩⟩
  have hcont_dx : Continuous dx :=
    (((continuous_const.sub continuous_fst).mul continuous_const).add
      (continuous_fst.mul continuous_const)).sub
    (((continuous_const.sub continuous_snd).mul continuous_const).add
      (continuous_snd.mul continuous_const))
  have hcont_dy : Continuous dy :=
    (((continuous_const.sub continuous_fst).mul continuous_const).add
      (continuous_fst.mul continuous_const)).sub
    (((continuous_const.sub continuous_snd).mul continuous_const).add
      (continuous_snd.mul continuous_const))
  have hcont : ContinuousOn f S := ((hcont_dx.pow 2).add (hcont_dy.pow 2)).continuousOn
  obtain ⟨⟨s₀, t₀⟩, ⟨hs₀, ht₀⟩, hmin⟩ := hcomp.exists_isMinOn hne hcont
  let x₀ : Plane := (1 - s₀) • u₁ + s₀ • v₁
  let y₀ : Plane := (1 - t₀) • u₂ + t₀ • v₂
  have hx₀ : x₀ ∈ segment ℝ u₁ v₁ := by
    rw [segment_eq_image]; exact ⟨s₀, hs₀, rfl⟩
  have hy₀ : y₀ ∈ segment ℝ u₂ v₂ := by
    rw [segment_eq_image]; exact ⟨t₀, ht₀, rfl⟩
  have hne_xy : x₀ ≠ y₀ := by
    intro h; rw [h] at hx₀; exact Set.disjoint_left.mp hdisj hx₀ hy₀
  have hdist₀ : dist x₀ y₀ = Real.sqrt (f (s₀, t₀)) := by
    rw [dist_plane_eq_sqrt]
    rfl
  have hδpos : 0 < Real.sqrt (f (s₀, t₀)) := by
    rw [← hdist₀]
    exact dist_pos.mpr hne_xy
  refine ⟨Real.sqrt (f (s₀, t₀)), hδpos, fun x hx y hy => ?_⟩
  rw [segment_eq_image] at hx hy
  rcases hx with ⟨s, hs, rfl⟩
  rcases hy with ⟨t, ht, rfl⟩
  have hdist_xy : dist ((1 - s) • u₁ + s • v₁) ((1 - t) • u₂ + t • v₂) = Real.sqrt (f (s, t)) := by
    rw [dist_plane_eq_sqrt]
    rfl
  rw [hdist_xy]
  exact Real.sqrt_le_sqrt (hmin ⟨hs, ht⟩)

private lemma segment_disjoint_of_open_disjoint {n : ℕ} {p : Fin n → Plane}
    (hinj : Function.Injective p)
    {i j k l : Fin n} (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (hdisj1 : Disjoint (openSegment ℝ (p i) (p j)) (Set.range p))
    (hdisj2 : Disjoint (openSegment ℝ (p k) (p l)) (Set.range p))
    (hopen : ¬ (openSegment ℝ (p i) (p j) ∩ openSegment ℝ (p k) (p l)).Nonempty) :
    Disjoint (segment ℝ (p i) (p j)) (segment ℝ (p k) (p l)) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  rw [← insert_endpoints_openSegment] at hx1 hx2
  rcases hx1 with rfl | rfl | hx1
  · rcases hx2 with h | h | hx2
    · exact hik (hinj h)
    · exact hil (hinj h)
    · exact Set.disjoint_left.mp hdisj2 hx2 ⟨i, rfl⟩
  · rcases hx2 with h | h | hx2
    · exact hjk (hinj h)
    · exact hjl (hinj h)
    · exact Set.disjoint_left.mp hdisj2 hx2 ⟨j, rfl⟩
  · rcases hx2 with rfl | rfl | hx2
    · exact Set.disjoint_left.mp hdisj1 hx1 ⟨k, rfl⟩
    · exact Set.disjoint_left.mp hdisj1 hx1 ⟨l, rfl⟩
    · exact hopen ⟨x, hx1, hx2⟩

private lemma openSegment_disjoint_of_perturbation {u₁ v₁ u₂ v₂ u₁' v₁' u₂' v₂' : Plane}
    {δ : ℝ}
    (hsep : ∀ x ∈ segment ℝ u₁ v₁, ∀ y ∈ segment ℝ u₂ v₂, δ ≤ dist x y)
    (hu₁ : dist u₁' u₁ < δ / 2) (hv₁ : dist v₁' v₁ < δ / 2)
    (hu₂ : dist u₂' u₂ < δ / 2) (hv₂ : dist v₂' v₂ < δ / 2) :
    ¬ (openSegment ℝ u₁' v₁' ∩ openSegment ℝ u₂' v₂').Nonempty := by
  rintro ⟨w, hw1, hw2⟩
  rw [openSegment_eq_image] at hw1 hw2
  rcases hw1 with ⟨s, ⟨hs0, hs1⟩, rfl⟩
  rcases hw2 with ⟨t, ⟨ht0, ht1⟩, hweq⟩
  let x : Plane := (1 - s) • u₁ + s • v₁
  let y : Plane := (1 - t) • u₂ + t • v₂
  have hx : x ∈ segment ℝ u₁ v₁ := by
    rw [segment_eq_image]
    exact ⟨s, ⟨le_of_lt hs0, le_of_lt hs1⟩, rfl⟩
  have hy : y ∈ segment ℝ u₂ v₂ := by
    rw [segment_eq_image]
    exact ⟨t, ⟨le_of_lt ht0, le_of_lt ht1⟩, rfl⟩
  have h1 : dist ((1 - s) • u₁' + s • v₁') x < δ / 2 := by
    rw [dist_eq_norm]
    have hdiff : ((1 - s) • u₁' + s • v₁') - x = (1 - s) • (u₁' - u₁) + s • (v₁' - v₁) := by
      simp only [x]; module
    rw [hdiff]
    have htri := norm_add_le ((1 - s) • (u₁' - u₁)) (s • (v₁' - v₁))
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith),
      ← dist_eq_norm, ← dist_eq_norm] at htri
    nlinarith
  have h2 : dist ((1 - t) • u₂' + t • v₂') y < δ / 2 := by
    rw [dist_eq_norm]
    have hdiff : ((1 - t) • u₂' + t • v₂') - y = (1 - t) • (u₂' - u₂) + t • (v₂' - v₂) := by
      simp only [y]; module
    rw [hdiff]
    have htri := norm_add_le ((1 - t) • (u₂' - u₂)) (t • (v₂' - v₂))
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith),
      ← dist_eq_norm, ← dist_eq_norm] at htri
    nlinarith
  have hle := hsep x hx y hy
  have htri2 : dist x y ≤ dist x ((1 - s) • u₁' + s • v₁') + dist ((1 - s) • u₁' + s • v₁') y :=
    dist_triangle _ _ _
  have h1' : dist x ((1 - s) • u₁' + s • v₁') < δ / 2 := by
    rw [dist_comm]; exact h1
  have h2' : dist ((1 - s) • u₁' + s • v₁') y < δ / 2 := by
    dsimp only at hweq
    rw [← hweq]; exact h2
  linarith

private lemma isOnePlaneDrawing_smul {n : ℕ} {G : SimpleGraph (Fin n)} {q : Fin n → Plane}
    {c : ℝ} (hc : 0 < c) (hq : IsOnePlaneDrawing G q) :
    IsOnePlaneDrawing G (fun i => c • q i) := by
  have hcne : c ≠ 0 := ne_of_gt hc
  have hsmul_inj : Function.Injective (fun x : Plane => c • x) := smul_right_injective Plane hcne
  have hopen_smul : ∀ u v : Plane,
      openSegment ℝ (c • u) (c • v) = (fun x : Plane => c • x) '' openSegment ℝ u v := by
    intro u v
    ext w
    simp only [openSegment_eq_image, Set.mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨(1 - s) • u + s • v, ⟨s, hs, rfl⟩, ?_⟩
      rw [smul_add, smul_comm c (1 - s), smul_comm c s]
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      refine ⟨s, hs, ?_⟩
      rw [smul_add, smul_comm c (1 - s), smul_comm c s]
  have hedge_smul : ∀ e : Sym2 (Fin n),
      edgeInterior (fun i => c • q i) e = (fun x : Plane => c • x) '' edgeInterior q e := by
    intro e
    refine Sym2.ind (fun i j => ?_) e
    simpa [edgeInterior] using hopen_smul (q i) (q j)
  refine ⟨hsmul_inj.comp hq.1, ?_⟩
  intro e he
  have hqe := hq.2 e he
  refine ⟨?_, ?_⟩
  · rw [hedge_smul e, show Set.range (fun i => c • q i) = (fun x : Plane => c • x) '' Set.range q by
      ext x; simp]
    exact Set.disjoint_image_of_injective hsmul_inj hqe.1
  · have hset_eq :
        {f ∈ G.edgeSet | f ≠ e ∧
          (edgeInterior (fun i => c • q i) e ∩ edgeInterior (fun i => c • q i) f).Nonempty} =
        {f ∈ G.edgeSet | f ≠ e ∧ (edgeInterior q e ∩ edgeInterior q f).Nonempty} := by
      ext f
      simp only [Set.mem_ofPred_eq, hedge_smul, ← Set.image_inter hsmul_inj, Set.image_nonempty]
    rw [hset_eq]
    exact hqe.2

end OMA.P_mo_314983_R2_H1

theorem OMA.solution : OMA.R_mo_314983_R2.H1 := by
  classical
  dsimp only [OMA.R_mo_314983_R2.H1]
  intro n G p hp
  open OMA.S_mo_314983 OMA.P_mo_314983_R2_H1 in
  change ∃ B : Fin n → Fin 2 → ℤ, gen B ∧ IsOnePlaneDrawing G (pos ∘ B)
  -- Collect all pairs of vertex-disjoint edges of G whose open interiors are disjoint under p
  let badPairs : Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
    Finset.univ.filter fun t =>
      G.Adj t.1.1 t.1.2 ∧ G.Adj t.2.1 t.2.2 ∧
      t.1.1 ≠ t.2.1 ∧ t.1.1 ≠ t.2.2 ∧ t.1.2 ≠ t.2.1 ∧ t.1.2 ≠ t.2.2 ∧
      ¬ (openSegment ℝ (p t.1.1) (p t.1.2) ∩ openSegment ℝ (p t.2.1) (p t.2.2)).Nonempty
  have hsep_each : ∀ t ∈ badPairs,
      ∃ δ : ℝ, 0 < δ ∧
        ∀ x ∈ segment ℝ (p t.1.1) (p t.1.2), ∀ y ∈ segment ℝ (p t.2.1) (p t.2.2), δ ≤ dist x y := by
    intro t ht
    simp only [badPairs, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rcases ht with ⟨hadj1, hadj2, h1, h2, h3, h4, hopen⟩
    have hdisj1 : Disjoint (openSegment ℝ (p t.1.1) (p t.1.2)) (Set.range p) := by
      have := (hp.2 s(t.1.1, t.1.2) (by simpa [SimpleGraph.mem_edgeSet] using hadj1)).1
      simpa [edgeInterior] using this
    have hdisj2 : Disjoint (openSegment ℝ (p t.2.1) (p t.2.2)) (Set.range p) := by
      have := (hp.2 s(t.2.1, t.2.2) (by simpa [SimpleGraph.mem_edgeSet] using hadj2)).1
      simpa [edgeInterior] using this
    exact exists_pos_dist_of_disjoint_segments
      (segment_disjoint_of_open_disjoint hp.1 h1 h2 h3 h4 hdisj1 hdisj2 hopen)
  have hδ_exists : ∃ δ : ℝ, 0 < δ ∧
      ∀ t ∈ badPairs, ∀ x ∈ segment ℝ (p t.1.1) (p t.1.2),
        ∀ y ∈ segment ℝ (p t.2.1) (p t.2.2), δ ≤ dist x y := by
    choose f hf using hsep_each
    by_cases hne : badPairs.Nonempty
    · let δ := badPairs.inf' hne fun t => if ht : t ∈ badPairs then f t ht else 1
      have hδpos : 0 < δ := by
        rw [Finset.lt_inf'_iff]
        intro t ht
        simp [ht, (hf t ht).1]
      refine ⟨δ, hδpos, fun t ht x hx y hy => ?_⟩
      have hle : δ ≤ f t ht := by
        have := Finset.inf'_le (fun t => if ht : t ∈ badPairs then f t ht else 1) ht
        simpa [ht] using this
      exact le_trans hle ((hf t ht).2 x hx y hy)
    · refine ⟨1, zero_lt_one, fun t ht => absurd ⟨t, ht⟩ hne⟩
  obtain ⟨δ, hδpos, hδsep⟩ := hδ_exists
  obtain ⟨r, hgenQ, hdist⟩ := exists_rat_gen_approx n p (δ / 2) (by linarith)
  have hdrawQ : IsOnePlaneDrawing G (posQ ∘ r) := by
    refine ⟨injective_posQ_comp hgenQ, ?_⟩
    intro e he
    refine Sym2.ind (fun i j => ?_) e he
    intro hij
    have hij_adj : G.Adj i j := by simpa [SimpleGraph.mem_edgeSet] using hij
    refine ⟨?_, ?_⟩
    · simpa [edgeInterior] using disjoint_openSegment_range_Q hgenQ (G.ne_of_adj hij_adj)
    · have hsub :
          {f ∈ G.edgeSet | f ≠ s(i, j) ∧
            (edgeInterior (posQ ∘ r) s(i, j) ∩ edgeInterior (posQ ∘ r) f).Nonempty} ⊆
          {f ∈ G.edgeSet | f ≠ s(i, j) ∧ (edgeInterior p s(i, j) ∩ edgeInterior p f).Nonempty} := by
        intro f hf
        refine Sym2.ind (fun k l => ?_) f hf
        intro hkl
        have hkl_adj : G.Adj k l := by simpa [SimpleGraph.mem_edgeSet] using hkl.1
        refine ⟨hkl.1, hkl.2.1, ?_⟩
        have hne_edge : s(i, j) ≠ s(k, l) := Ne.symm hkl.2.1
        have hopenQ : (openSegment ℝ (posQ (r i)) (posQ (r j)) ∩
            openSegment ℝ (posQ (r k)) (posQ (r l))).Nonempty := by
          simpa [edgeInterior] using hkl.2.2
        have hik : i ≠ k := by
          intro h; subst h
          have hjl : j ≠ l := fun hjl => by subst hjl; exact hne_edge rfl
          exact openSegment_disjoint_of_shared_left_Q hgenQ (G.ne_of_adj hij_adj)
            (G.ne_of_adj hkl_adj) hjl hopenQ
        have hil : i ≠ l := by
          intro h; subst h
          have hjk : j ≠ k := fun hjk => by subst hjk; exact hne_edge Sym2.eq_swap
          rw [openSegment_symm ℝ (posQ (r k)) (posQ (r i))] at hopenQ
          exact openSegment_disjoint_of_shared_left_Q hgenQ (G.ne_of_adj hij_adj)
            (G.ne_of_adj hkl_adj).symm hjk hopenQ
        have hjk : j ≠ k := by
          intro h; subst h
          have hil' : i ≠ l := fun hil' => by subst hil'; exact hne_edge Sym2.eq_swap
          rw [openSegment_symm ℝ (posQ (r i)) (posQ (r j))] at hopenQ
          exact openSegment_disjoint_of_shared_left_Q hgenQ (G.ne_of_adj hij_adj).symm
            (G.ne_of_adj hkl_adj) hil' hopenQ
        have hjl : j ≠ l := by
          intro h; subst h
          rw [openSegment_symm ℝ (posQ (r i)) (posQ (r j)),
            openSegment_symm ℝ (posQ (r k)) (posQ (r j))] at hopenQ
          exact openSegment_disjoint_of_shared_left_Q hgenQ (G.ne_of_adj hij_adj).symm
            (G.ne_of_adj hkl_adj).symm hik hopenQ
        by_contra hnot
        have hmem_bad : ((i, j), (k, l)) ∈ badPairs := by
          simp only [badPairs, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hij_adj, hkl_adj, hik, hil, hjk, hjl, by simpa [edgeInterior] using hnot⟩
        exact openSegment_disjoint_of_perturbation (hδsep _ hmem_bad)
          (hdist i) (hdist j) (hdist k) (hdist l) hopenQ
      exact le_trans (Set.ncard_le_ncard hsub (Set.toFinite _)) (hp.2 s(i, j) hij).2
  -- Clear denominators to obtain an integral placement B
  let D : ℕ := ∏ i : Fin n, (r i 0).den * (r i 1).den
  have hDpos : 0 < D := by
    refine Finset.prod_pos fun i _ => mul_pos (r i 0).pos (r i 1).pos
  have hD_dvd : ∀ (i : Fin n) (c : Fin 2), (r i c).den ∣ D := by
    intro i c
    have hmem : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
    have hprod := Finset.dvd_prod_of_mem (fun j : Fin n => (r j 0).den * (r j 1).den) hmem
    fin_cases c
    · exact dvd_trans (dvd_mul_right _ _) hprod
    · exact dvd_trans (dvd_mul_left _ _) hprod
  let B : Fin n → Fin 2 → ℤ := fun i c => (r i c).num * ((D / (r i c).den : ℕ) : ℤ)
  have hB_eq : ∀ (i : Fin n) (c : Fin 2), (B i c : ℚ) = (D : ℚ) * r i c := by
    intro i c
    have hdvd := hD_dvd i c
    have hden_ne : ((r i c).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (r i c).den_nz
    have hmul : (((D / (r i c).den : ℕ) : ℚ) * ((r i c).den : ℚ)) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hnum : ((r i c).num : ℚ) = r i c * ((r i c).den : ℚ) :=
      (div_eq_iff hden_ne).mp (Rat.num_div_den (r i c))
    calc
      (B i c : ℚ) = ((r i c).num : ℚ) * ((D / (r i c).den : ℕ) : ℚ) := by
        simp only [B, Int.cast_mul, Int.cast_natCast]
      _ = r i c * (((r i c).den : ℚ) * ((D / (r i c).den : ℕ) : ℚ)) := by
        rw [hnum]; ring
      _ = r i c * (D : ℚ) := by
        rw [mul_comm ((r i c).den : ℚ), hmul]
      _ = (D : ℚ) * r i c := mul_comm _ _
  have hD_neQ : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hDpos)
  have hgenB : gen B := by
    refine ⟨?_, ?_⟩
    · intro i j hij heq
      rw [hB_eq i 0, hB_eq j 0] at heq
      exact hgenQ.1 i j hij (mul_left_cancel₀ hD_neQ heq)
    · intro i j k hij hik hjk heq
      have hscale : ori (B i) (B j) (B k) = (D : ℚ) ^ 2 * oriQ (r i) (r j) (r k) := by
        simp only [ori, oriQ, hB_eq]
        ring
      rw [hscale] at heq
      rcases mul_eq_zero.mp heq with hD0 | hori0
      · exact pow_ne_zero 2 hD_neQ hD0
      · exact hgenQ.2 i j k hij hik hjk hori0
  have hposB : (pos ∘ B) = fun i => (D : ℝ) • (posQ ∘ r) i := by
    funext i
    ext c
    simp only [Function.comp_apply, PiLp.smul_apply, smul_eq_mul, pos, posQ, WithLp.ofLp_toLp]
    have h1 := congrArg (fun q : ℚ => (q : ℝ)) (hB_eq i c)
    simpa [Rat.cast_mul] using h1
  refine ⟨B, hgenB, ?_⟩
  rw [hposB]
  exact isOnePlaneDrawing_smul (Nat.cast_pos.mpr hDpos) hdrawQ
