import OMAStatements.S_opg_fixed_point_logic_with_counting

open scoped BigOperators

namespace OMA.MatchingFPC

open S_opg_fixed_point_logic_with_counting

noncomputable section

open Classical

variable {V : Type} [Fintype V] [DecidableEq V]

private def crosses (C : Finset V) (e : V × V) : ℤ :=
  if (e.1 ∈ C ↔ e.2 ∈ C) then 0 else 1

private def cut (w : V × V → ℤ) (C : Finset V) : ℤ :=
  ∑ e, w e * crosses C e

private theorem cut_submodular (w : V × V → ℤ) (hw : ∀ e, 0 ≤ w e)
    (A B : Finset V) : cut w (A ∩ B) + cut w (A ∪ B) ≤ cut w A + cut w B := by
  simp only [cut, ← Finset.sum_add_distrib, ← mul_add]
  apply Finset.sum_le_sum
  intro e _
  apply mul_le_mul_of_nonneg_left _ (hw e)
  rcases e with ⟨x, y⟩
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;>
    by_cases hx' : x ∈ B <;> by_cases hy' : y ∈ B <;>
    simp [crosses, hx, hy, hx', hy']

private theorem cut_posimodular (w : V × V → ℤ) (hw : ∀ e, 0 ≤ w e)
    (A B : Finset V) : cut w (A \ B) + cut w (B \ A) ≤ cut w A + cut w B := by
  simp only [cut, ← Finset.sum_add_distrib, ← mul_add]
  apply Finset.sum_le_sum
  intro e _
  apply mul_le_mul_of_nonneg_left _ (hw e)
  rcases e with ⟨x, y⟩
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;>
    by_cases hx' : x ∈ B <;> by_cases hy' : y ∈ B <;>
    simp [crosses, hx, hy, hx', hy']

private def IsLeastCut (w : V × V → ℤ) (s t : V) (C : Finset V) : Prop :=
  s ∈ C ∧ t ∉ C ∧ ∀ A : Finset V, s ∈ A → t ∉ A →
    cut w C < cut w A ∨ cut w C = cut w A ∧ C ⊆ A

private def cutCost (w : V × V → ℤ) (C : Finset V) : ℤ :=
  (Fintype.card V + 1 : ℤ) * cut w C + C.card

private theorem cut_le_of_cost_le (w : V × V → ℤ) {A B : Finset V}
    (hAB : cutCost w A ≤ cutCost w B) : cut w A ≤ cut w B := by
  by_contra! h
  have hmul := mul_le_mul_of_nonneg_left (show cut w B + 1 ≤ cut w A by omega)
    (show 0 ≤ (Fintype.card V + 1 : ℤ) by positivity)
  dsimp [cutCost] at hAB
  rw [mul_add, mul_one] at hmul
  have := Finset.card_le_univ B
  omega

private theorem leastCut_of_min_cost (w : V × V → ℤ) (hw : ∀ e, 0 ≤ w e)
    {s t : V} {C : Finset V} (hsC : s ∈ C) (htC : t ∉ C)
    (hmin : ∀ A : Finset V, s ∈ A → t ∉ A → cutCost w C ≤ cutCost w A) :
    IsLeastCut w s t C := by
  refine ⟨hsC, htC, fun A hs ht => ?_⟩
  have hCA := cut_le_of_cost_le w (hmin A hs ht)
  rcases lt_or_eq_of_le hCA with h | h
  · exact Or.inl h
  refine Or.inr ⟨h, ?_⟩
  have hi := hmin (C ∩ A) (by simp [hs, hsC]) (by simp [htC])
  have hu := hmin (C ∪ A) (by simp [hsC]) (by simp [ht, htC])
  have hsub := cut_submodular w hw C A
  have hUi := cut_le_of_cost_le w hu
  have hCi := cut_le_of_cost_le w hi
  have hEq : cut w (C ∩ A) = cut w C := by omega
  dsimp [cutCost] at hi
  rw [hEq] at hi
  have hle : C.card ≤ (C ∩ A).card := by omega
  have heq : C ∩ A = C := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hle
  exact heq ▸ Finset.inter_subset_right

private theorem exists_leastCut (w : V × V → ℤ) (hw : ∀ e, 0 ≤ w e)
    {s t : V} (hst : s ≠ t) : ∃ C, IsLeastCut w s t C := by
  let cuts := Finset.univ.filter (fun C : Finset V => s ∈ C ∧ t ∉ C)
  have hc : cuts.Nonempty := ⟨{s}, by simpa [cuts] using hst.symm⟩
  obtain ⟨C, hC, hmin⟩ := Finset.exists_min_image cuts (cutCost w) hc
  have hcC : s ∈ C ∧ t ∉ C := by simpa [cuts] using hC
  exact ⟨C, leastCut_of_min_cost w hw hcC.1 hcC.2 (fun A hs ht => hmin A (by simp [cuts, hs, ht]))⟩

private theorem leastCut_le {w : V × V → ℤ} {s t : V} {A B : Finset V}
    (hA : IsLeastCut w s t A) (hs : s ∈ B) (ht : t ∉ B) : cut w A ≤ cut w B := by
  rcases hA.2.2 B hs ht with h | h
  · exact h.le
  · exact h.1.le

private theorem leastCut_subset {w : V × V → ℤ} {s t : V} {A B : Finset V}
    (hA : IsLeastCut w s t A) (hs : s ∈ B) (ht : t ∉ B)
    (heq : cut w A = cut w B) : A ⊆ B :=
  (hA.2.2 B hs ht).resolve_left (by omega) |>.2

private theorem leastCut_laminar {w : V × V → ℤ} (hw : ∀ e, 0 ≤ w e)
    {s u t : V} {A B : Finset V} (hA : IsLeastCut w s t A) (hB : IsLeastCut w u t B) :
    A ⊆ B ∨ B ⊆ A ∨ Disjoint A B := by
  have hAt := hA.2.1
  have hBt := hB.2.1
  have hsA := hA.1
  have huB := hB.1
  have hAB := cut_submodular w hw A B
  by_cases hsB : s ∈ B
  · have h1 := leastCut_le hA (B := A ∩ B) (by simp [hsA, hsB]) (by simp [hAt])
    have h2 := leastCut_le hB (B := A ∪ B) (by simp [huB]) (by simp [hAt, hBt])
    exact Or.inl ((leastCut_subset hA (B := A ∩ B) (by simp [hsA, hsB])
      (by simp [hAt]) (by omega)).trans Finset.inter_subset_right)
  by_cases huA : u ∈ A
  · have h1 := leastCut_le hB (B := A ∩ B) (by simp [huA, huB]) (by simp [hAt])
    have h2 := leastCut_le hA (B := A ∪ B) (by simp [hsA]) (by simp [hAt, hBt])
    exact Or.inr (Or.inl ((leastCut_subset hB (B := A ∩ B) (by simp [huA, huB])
      (by simp [hAt]) (by omega)).trans Finset.inter_subset_left))
  have hd := cut_posimodular w hw A B
  have h1 := leastCut_le hA (B := A \ B) (by simp [hsA, hsB]) (by simp [hAt])
  have h2 := leastCut_le hB (B := B \ A) (by simp [huB, huA]) (by simp [hBt])
  have hsub := leastCut_subset hA (B := A \ B) (by simp [hsA, hsB]) (by simp [hAt])
    (by omega)
  exact Or.inr (Or.inr (Finset.disjoint_left.mpr fun x hxA hxB =>
    (Finset.mem_sdiff.mp (hsub hxA)).2 hxB))

private theorem even_card_biUnion {ι : Type} (I : Finset ι) (D : ι → Finset V)
    (hd : (I : Set ι).PairwiseDisjoint D) (he : ∀ i ∈ I, Even (D i).card) :
    Even (I.biUnion D).card := by
  rw [Finset.card_biUnion hd]
  rw [Finset.even_sum_iff_even_card_odd]
  have hz : I.filter (fun i => Odd (D i).card) = ∅ := by
    simpa [Finset.filter_eq_empty_iff] using he
  simp [hz]

/-- An odd cut on an even vertex set is witnessed at the same capacity bound by the
inclusion-minimal minimum cut for some ordered pair of vertices. -/
private theorem least_odd_cut (w : V × V → ℤ) (hw : ∀ e, 0 ≤ w e)
    (hV : Even (Fintype.card V)) (k : ℤ)
    (h : ∀ s t C, IsLeastCut w s t C → cut w C ≤ k → Even C.card) :
    ∀ A, cut w A ≤ k → Even A.card := by
  let key := fun v : V => fun A : Finset V => cut w A ≤ k → v ∈ A
  let cls := fun r : V => Finset.univ.filter fun v => key v = key r
  have hcls : ∀ r : V, Even (cls r).card := by
    intro r
    let B := Finset.univ.filter fun C : Finset V =>
      (∃ s, IsLeastCut w s r C) ∧ cut w C ≤ k
    let I := B.filter fun C => ∀ D ∈ B, C ⊆ D → D ⊆ C
    have hI (C : Finset V) : C ∈ I ↔ C ∈ B ∧ ∀ D ∈ B, C ⊆ D → D ⊆ C :=
      Finset.mem_filter
    have hB (C : Finset V) : C ∈ B ↔ (∃ s, IsLeastCut w s r C) ∧ cut w C ≤ k := by
      simp [B]
    have hdis : (I : Set (Finset V)).PairwiseDisjoint id := by
      intro C hC D hD hne
      change C ∈ I at hC
      change D ∈ I at hD
      obtain ⟨s, hs⟩ := ((hB C).mp ((hI C).mp hC).1).1
      obtain ⟨t, ht⟩ := ((hB D).mp ((hI D).mp hD).1).1
      rcases leastCut_laminar hw hs ht with hd | hd | hd
      · exact (hne (Finset.Subset.antisymm hd (((hI C).mp hC).2 D ((hI D).mp hD).1 hd))).elim
      · exact (hne (Finset.Subset.antisymm (((hI D).mp hD).2 C ((hI C).mp hC).1 hd) hd)).elim
      · exact hd
    have hcover (C : Finset V) (hCB : C ∈ B) : ∃ D ∈ I, C ⊆ D := by
      let F := B.filter fun D => C ⊆ D
      have hF : F.Nonempty := ⟨C, by simp [F, hCB]⟩
      obtain ⟨D, hD, hmax⟩ := Finset.exists_max_image F Finset.card hF
      have hDF : D ∈ B ∧ C ⊆ D := Finset.mem_filter.mp hD
      refine ⟨D, (hI D).mpr ⟨hDF.1, fun E hEB hDE => ?_⟩, hDF.2⟩
      have he : E ∈ F := Finset.mem_filter.mpr ⟨hEB, hDF.2.trans hDE⟩
      exact (Finset.eq_of_subset_of_card_le hDE (hmax _ he)).ge
    have hEven : Even (I.biUnion id).card := even_card_biUnion I id hdis (by
      intro C hC
      obtain ⟨⟨s, hs⟩, hc⟩ := (hB C).mp ((hI C).mp hC).1
      exact h s r C hs hc)
    have hEq : cls r = (I.biUnion id)ᶜ := by
      ext v
      simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
        Finset.mem_biUnion, id_eq]
      constructor
      · intro hv
        rintro ⟨C, hC, hvC⟩
        obtain ⟨⟨s, hs⟩, hc⟩ := (hB C).mp ((hI C).mp hC).1
        have hvr : key r C := congrFun hv C ▸ (fun _ => hvC : key v C)
        exact hs.2.1 (hvr hc)
      · intro hv
        funext C
        apply propext
        by_cases hc : cut w C ≤ k
        · have hsymm : cut w Cᶜ = cut w C := by
            unfold cut
            congr 1
            funext e
            congr 1
            simp only [crosses, Finset.mem_compl, not_iff_not]
          suffices ha : ∀ A, cut w A ≤ k → v ∈ A → r ∈ A by
            refine ⟨fun hvr _ => ha _ hc (hvr hc), fun hrv _ => ?_⟩
            by_contra hvc
            have := ha Cᶜ (hsymm ▸ hc) (Finset.mem_compl.mpr hvc)
            exact Finset.mem_compl.mp this (hrv hc)
          intro A hA hvA
          by_contra hrA
          obtain ⟨D, hD⟩ := exists_leastCut w hw (show v ≠ r by rintro rfl; exact hrA hvA)
          have hDB := (hB D).mpr ⟨⟨v, hD⟩, (leastCut_le hD hvA hrA).trans hA⟩
          obtain ⟨E, hEI, hDE⟩ := hcover D hDB
          exact hv ⟨E, hEI, hDE hD.1⟩
        · simp [key, hc]
    rw [hEq, Finset.card_compl]
    exact hV.tsub hEven
  intro A hA
  let fibers := A.image key
  let pieces := fun f => A.filter fun v => key v = f
  have hAeq : fibers.biUnion pieces = A := by
    ext v
    simp only [fibers, pieces, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
    exact ⟨fun ⟨_, _, h, _⟩ => h, fun h => ⟨key v, ⟨v, h, rfl⟩, h, rfl⟩⟩
  rw [← hAeq]
  apply even_card_biUnion
  · intro f _ g _ hfg
    exact Finset.disjoint_left.mpr fun v hf hg =>
      hfg ((Finset.mem_filter.mp hf).2.symm.trans (Finset.mem_filter.mp hg).2)
  · intro f hf
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hf
    have hp : pieces (key r) = cls r := by
      ext v
      simp only [pieces, cls, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨And.right, fun hv => ⟨(congrFun hv A).mpr (fun _ => hr) hA, hv⟩⟩
    rw [hp]
    exact hcls r

private def clip (lo hi x : ℤ) : ℤ :=
  max lo (min hi x)

private theorem clip_mem {lo hi : ℤ} (h : lo ≤ hi) (x : ℤ) :
    lo ≤ clip lo hi x ∧ clip lo hi x ≤ hi :=
  ⟨le_max_left .., max_le h (min_le_left ..)⟩

private theorem clip_sq_le {lo hi y : ℤ} (hl : lo ≤ y) (hh : y ≤ hi) (x : ℤ) :
    (clip lo hi x - y)^2 ≤ (x - y)^2 := by
  by_cases h : x < lo
  · rw [clip, min_eq_right (by omega), max_eq_left h.le]
    nlinarith [mul_nonneg (show 0 ≤ lo - x by omega) (show 0 ≤ y + y - x - lo by omega)]
  by_cases h' : hi < x
  · rw [clip, min_eq_left h'.le, max_eq_right (hl.trans hh)]
    nlinarith [mul_nonneg (show 0 ≤ x - hi by omega) (show 0 ≤ x + hi - y - y by omega)]
  rw [clip, min_eq_right (by omega), max_eq_right (by omega)]

private def sqDist {ι : Type} [Fintype ι] (p q : ι → ℤ) : ℤ :=
  ∑ i, (p i - q i)^2

private def dot {ι : Type} [Fintype ι] (g p : ι → ℤ) : ℤ :=
  ∑ i, g i * p i

private theorem step_distance {ι : Type} [Fintype ι] (l u p q g : ι → ℤ)
    (hq : ∀ i, l i ≤ q i ∧ q i ≤ u i) {B : ℤ} (hg : ∀ i, |g i| ≤ B) :
    sqDist (fun i => clip (l i) (u i) (p i - g i)) q ≤
      sqDist p q - 2 * dot g (fun i => p i - q i) + Fintype.card ι * B^2 := by
  calc
    _ ≤ ∑ i, (p i - g i - q i)^2 :=
      Finset.sum_le_sum fun i _ => clip_sq_le (hq i).1 (hq i).2 _
    _ = ∑ i, ((p i - q i)^2 - 2 * (g i * (p i - q i)) + (g i)^2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hs : ∑ i, (g i)^2 ≤ ∑ _ : ι, B^2 :=
        Finset.sum_le_sum fun i _ => sq_le_sq.mpr ((hg i).trans (le_abs_self B))
      simpa [sqDist, dot] using add_le_add_right hs
        (sqDist p q - 2 * dot g (fun i => p i - q i))

private theorem distance_bounded {ι : Type} [Fintype ι] (p q : ι → ℤ) (D : ℤ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ D) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ D) :
    sqDist p q ≤ Fintype.card ι * D^2 := by
  have hs : sqDist p q ≤ ∑ _ : ι, D^2 := by
    apply Finset.sum_le_sum
    intro i _
    have := hp i
    have := hq i
    exact sq_le_sq.mpr ((abs_le.mpr ⟨by omega, by omega⟩).trans (le_abs_self D))
  simpa using hs

private theorem exists_stage (d : ℕ → ℤ) (R : ℕ) (h0 : d 0 ≤ R)
    (hd : ∀ i, 0 ≤ d i) (Good : ℕ → Prop)
    (hstep : ∀ i, ¬ Good i → d (i+1) < d i) :
    ∃ i ≤ R, Good i := by
  by_contra! h
  have hh : ∀ i ≤ R + 1, d i + i ≤ R := by
    intro i hi
    induction i with
    | zero => simpa using h0
    | succ i ih =>
      have h' : i ≤ R := by omega
      have := ih (by omega)
      have := hstep i (h i h')
      omega
  have := hh (R+1) (le_refl _)
  have := hd (R+1)
  omega

private def sign (a : ℤ) : ℤ :=
  if 0 < a then 1 else if a < 0 then -1 else 0

private theorem sign_mul (a : ℤ) : sign a * a = |a| := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · simp [sign, h, h.not_gt, abs_of_neg h]
  · simp
  · simp [sign, h, abs_of_pos h]

private theorem sign_mul_le (a b : ℤ) : sign a * b ≤ |b| := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · simpa [sign, h, h.not_gt] using neg_le_abs b
  · simpa [sign] using abs_nonneg b
  · simpa [sign, h] using le_abs_self b

private def variation (w : V × V → ℤ) (p : V → ℤ) : ℤ :=
  ∑ e, w e * |p e.1 - p e.2|

private def cutGradient (w : V × V → ℤ) (p : V → ℤ) (i : V) : ℤ :=
  ∑ e, w e * sign (p e.1 - p e.2) * ((if e.1 = i then 1 else 0) - (if e.2 = i then 1 else 0))

private theorem abs_cutGradient (w : V × V → ℤ) (hw : ∀ e, 0 ≤ w e) (p : V → ℤ) (i : V) :
    |cutGradient w p i| ≤ ∑ e, w e := by
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (hw e)]
  have hs : |sign (p e.1 - p e.2)| ≤ 1 := by
    unfold sign
    split <;> first | decide | split <;> decide
  have hm : w e * |sign (p e.1 - p e.2)| ≤ w e := by
    simpa using mul_le_mul_of_nonneg_left hs (hw e)
  by_cases h1 : e.1 = i <;> by_cases h2 : e.2 = i <;>
    first | simpa [h1, h2] using hm | simpa [h1, h2] using hw e

private theorem dot_cutGradient (w : V × V → ℤ) (hw : ∀ e, 0 ≤ w e) (p q : V → ℤ) :
    variation w p - variation w q ≤ dot (cutGradient w p) (fun i => p i - q i) := by
  simp only [dot, cutGradient, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [variation, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro e _
  let a := p e.1 - p e.2
  let b := q e.1 - q e.2
  simp only [mul_assoc, ← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have h : p e.1 - q e.1 - (p e.2 - q e.2) = a - b := by dsimp [a, b]; ring
  change w e * |a| - w e * |b| ≤ w e * (sign a * (p e.1 - q e.1 - (p e.2 - q e.2)))
  rw [h, mul_sub, sign_mul, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (sign_mul_le a b) _) (hw e)

private def levelSet (p : V → ℤ) (a : ℤ) : Finset V :=
  Finset.univ.filter fun i => a < p i

private theorem sum_crosses_levels (D : ℤ) (p : V → ℤ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ D) (e : V × V) :
    ∑ a ∈ Finset.Ico (0 : ℤ) D, crosses (levelSet p a) e = |p e.1 - p e.2| := by
  simp only [crosses, levelSet, Finset.mem_filter, Finset.mem_univ, true_and]
  let lo := min (p e.1) (p e.2)
  let hi := max (p e.1) (p e.2)
  have hlo : 0 ≤ lo := le_min (hp _).1 (hp _).1
  have hhi : hi ≤ D := max_le (hp _).2 (hp _).2
  have habs : |p e.1 - p e.2| = hi - lo := by
    dsimp [hi, lo]
    rcases le_total (p e.1) (p e.2) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right h, min_eq_left h]
      omega
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left h, min_eq_right h]
  have he (a : ℤ) : (if (a < p e.1 ↔ a < p e.2) then (0 : ℤ) else 1) =
      if a ∈ Finset.Ico lo hi then 1 else 0 := by
    simp only [Finset.mem_Ico, lo, hi]
    split <;> split <;> omega
  have hf : (Finset.Ico (0 : ℤ) D).filter (· ∈ Finset.Ico lo hi) = Finset.Ico lo hi := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_Ico]
    omega
  simp only [he, ← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [habs, Int.card_Ico, Int.toNat_of_nonneg (sub_nonneg.mpr (le_trans (min_le_left ..) (le_max_left ..)))]

private theorem variation_levels (w : V × V → ℤ) (D : ℤ) (p : V → ℤ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ D) :
    variation w p = ∑ a ∈ Finset.Ico (0 : ℤ) D, cut w (levelSet p a) := by
  simp only [cut, variation]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_crosses_levels D p hp]

private def indicator (C : Finset V) (D : ℤ) (i : V) : ℤ :=
  if i ∈ C then D else 0

private theorem variation_indicator (w : V × V → ℤ) (C : Finset V) {D : ℤ} (hD : 0 ≤ D) :
    variation w (indicator C D) = D * cut w C := by
  simp only [variation, cut, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h1 : e.1 ∈ C <;> by_cases h2 : e.2 ∈ C <;>
    simp [indicator, crosses, h1, h2, abs_of_nonneg hD, mul_comm]

private def tieWeights (w : V × V → ℤ) (t : V) (e : V × V) : ℤ :=
  (Fintype.card V + 1 : ℤ) * w e + if e.2 = t then 1 else 0

private theorem tieWeights_nonneg (w : V × V → ℤ) (hw : ∀ e, 0 ≤ w e) (t : V) (e : V × V) :
    0 ≤ tieWeights w t e := by
  unfold tieWeights
  exact add_nonneg (mul_nonneg (by positivity) (hw e)) (by split <;> decide)

private theorem cut_tieWeights (w : V × V → ℤ) (t : V) (C : Finset V) (ht : t ∉ C) :
    cut (tieWeights w t) C = cutCost w C := by
  simp only [cut, cutCost, tieWeights, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  congr 1
  rw [Fintype.sum_prod_type]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [crosses, ht, iff_false, ite_not]
  rw [← Finset.sum_filter]
  simp

private def cutScale (N : ℕ) (B : ℤ) : ℤ :=
  (N + 1 : ℤ) * B^2 + 1

private def cutRounds (N : ℕ) (B : ℤ) : ℕ :=
  (N * (cutScale N B).toNat^2)

private def cutLower (D : ℤ) (s i : V) : ℤ :=
  if i = s then D else 0

private def cutUpper (D : ℤ) (t i : V) : ℤ :=
  if i = t then 0 else D

private def cutStep (D : ℤ) (w : V × V → ℤ) (s t : V) (p : V → ℤ) (i : V) : ℤ :=
  clip (cutLower D s i) (cutUpper D t i) (p i - cutGradient w p i)

private def cutState (B : ℤ) (w : V × V → ℤ) (s t : V) (j : ℕ) : V → ℤ :=
  (cutStep (cutScale (Fintype.card V) B) (tieWeights w t) s t)^[j]
    (cutLower (cutScale (Fintype.card V) B) s)

private theorem cutBounds {s t : V} (hst : s ≠ t) {D : ℤ} (hD : 0 ≤ D) (i : V) :
    cutLower D s i ≤ cutUpper D t i := by
  by_cases hs : i = s <;> by_cases ht : i = t <;> simp_all [cutLower, cutUpper]

private theorem cutState_bounds (B : ℤ) (w : V × V → ℤ) {s t : V} (hst : s ≠ t) (j : ℕ) (i : V) :
    let D := cutScale (Fintype.card V) B
    cutLower D s i ≤ cutState B w s t j i ∧ cutState B w s t j i ≤ cutUpper D t i := by
  have hD : 0 ≤ cutScale (Fintype.card V) B := by unfold cutScale; positivity
  cases j with
  | zero => exact ⟨le_rfl, cutBounds hst hD i⟩
  | succ j =>
    simp only [cutState, Function.iterate_succ_apply', cutStep]
    exact clip_mem (cutBounds hst hD i) _

/-- Bounded integer subgradient descent on cut potentials visits a threshold set
that minimizes the cut capacity, with cardinality as a tie breaker. -/
private theorem cutState_finds (B : ℤ) (w : V × V → ℤ) (hw : ∀ e, 0 ≤ w e)
    {s t : V} (hst : s ≠ t) (hB : ∑ e, tieWeights w t e ≤ B) :
    ∃ j ≤ cutRounds (Fintype.card V) B, ∃ a : ℤ, 0 ≤ a ∧
      a < cutScale (Fintype.card V) B ∧ IsLeastCut w s t (levelSet (cutState B w s t j) a) := by
  let N := Fintype.card V
  let D := cutScale N B
  let tw := tieWeights w t
  let p := cutState B w s t
  have hD : 0 < D := by dsimp [D, cutScale]; positivity
  have htw : ∀ e, 0 ≤ tw e := tieWeights_nonneg w hw t
  obtain ⟨C, hC⟩ := exists_leastCut w hw hst
  let q := indicator C D
  have hq (i : V) : cutLower D s i ≤ q i ∧ q i ≤ cutUpper D t i := by
    by_cases hs : i = s
    · subst i
      simp [cutLower, cutUpper, q, indicator, hC.1, hst]
    by_cases ht : i = t
    · subst i
      simp [cutLower, cutUpper, q, indicator, hC.2.1, hst.symm]
    simp only [cutLower, cutUpper, hs, ht, if_false, q, indicator]
    split <;> omega
  have hq' (i : V) : 0 ≤ q i ∧ q i ≤ D := by
    unfold q indicator
    split <;> omega
  have hp (j : ℕ) (i : V) : 0 ≤ p j i ∧ p j i ≤ D := by
    obtain ⟨hl, hu⟩ := cutState_bounds B w hst j i
    change cutLower D s i ≤ p j i at hl
    change p j i ≤ cutUpper D t i at hu
    unfold cutLower at hl
    unfold cutUpper at hu
    split at hl <;> split at hu <;> omega
  have hst' (j : ℕ) (a : ℤ) (ha : 0 ≤ a) (haD : a < D) :
      s ∈ levelSet (p j) a ∧ t ∉ levelSet (p j) a := by
    have hs := (cutState_bounds B w hst j s).1
    have ht := (cutState_bounds B w hst j t).2
    change cutLower D s s ≤ p j s at hs
    change p j t ≤ cutUpper D t t at ht
    simp only [cutLower, cutUpper, if_pos rfl] at hs ht
    simp [levelSet, lt_of_lt_of_le haD hs, not_lt.mpr (ht.trans ha)]
  let Good := fun j => ∃ a : ℤ, 0 ≤ a ∧ a < D ∧ cut tw (levelSet (p j) a) ≤ cut tw C
  have hR : (cutRounds N B : ℤ) = (N : ℤ) * D^2 := by
    simp [cutRounds, D, Int.toNat_of_nonneg hD.le]
  have h0 : sqDist (p 0) q ≤ (cutRounds N B : ℤ) := by
    rw [hR]
    exact distance_bounded _ _ _ (hp 0) hq'
  obtain ⟨j, hj, a, ha, haD, haC⟩ :=
    exists_stage (fun j => sqDist (p j) q) (cutRounds N B) h0 (fun _ => by
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _) Good (by
      intro j hj
      have hbad : ∀ a ∈ Finset.Ico (0 : ℤ) D, cut tw C + 1 ≤ cut tw (levelSet (p j) a) := by
        intro a ha
        obtain ⟨ha, haD⟩ := Finset.mem_Ico.mp ha
        have hbad := not_le.mp (fun h => hj ⟨a, ha, haD, h⟩)
        omega
      have hsum := Finset.sum_le_sum hbad
      rw [← variation_levels tw D (p j) (hp j)] at hsum
      simp only [Finset.sum_const, nsmul_eq_mul, Int.card_Ico, sub_zero, Int.toNat_of_nonneg hD.le] at hsum
      have hdot := dot_cutGradient tw htw (p j) q
      change variation tw (p j) - variation tw (indicator C D) ≤ _ at hdot
      rw [variation_indicator _ _ hD.le] at hdot
      rw [mul_add, mul_one] at hsum
      have hstep := step_distance (cutLower D s) (cutUpper D t) (p j) q (cutGradient tw (p j)) hq
        (fun i => (abs_cutGradient tw htw (p j) i).trans hB)
      have hps : p (j + 1) = cutStep D tw s t (p j) := by
        simp only [p, cutState, Function.iterate_succ_apply', D, N, tw]
      change sqDist (cutStep D tw s t (p j)) q ≤ _ at hstep
      rw [← hps] at hstep
      change _ ≤ _ - _ + (N : ℤ) * B^2 at hstep
      have hsc : D = (N : ℤ) * B^2 + B^2 + 1 := by dsimp [D, cutScale]; ring
      have hBB : 0 ≤ B^2 := sq_nonneg B
      have hNB : 0 ≤ (N : ℤ) * B^2 := by positivity
      omega)
  obtain ⟨hs, ht⟩ := hst' j a ha haD
  refine ⟨j, hj, a, ha, haD, leastCut_of_min_cost w hw hs ht (fun A hsA htA => ?_)⟩
  have hc : cutCost w C ≤ cutCost w A := by
    rcases hC.2.2 A hsA htA with h | ⟨h, hc⟩
    · have hmul := mul_le_mul_of_nonneg_left (show cut w C + 1 ≤ cut w A by omega)
        (show 0 ≤ (Fintype.card V + 1 : ℤ) by positivity)
      rw [mul_add, mul_one] at hmul
      have := Finset.card_le_univ C
      dsimp [cutCost]
      omega
    · simp [cutCost, h, Finset.card_le_card hc]
  rw [cut_tieWeights w t _ ht, cut_tieWeights w t C hC.2.1] at haC
  exact haC.trans hc

private def candidate (B : ℤ) (w : V × V → ℤ) (s t : V) (j : ℕ) (a : ℤ) : Prop :=
  j ≤ cutRounds (Fintype.card V) B ∧ 0 ≤ a ∧ a < cutScale (Fintype.card V) B

private def bestLevel (B : ℤ) (w : V × V → ℤ) (s t : V) (j : ℕ) (a : ℤ) : Prop :=
  candidate B w s t j a ∧ ∀ l b, candidate B w s t l b →
    cutCost w (levelSet (cutState B w s t j) a) ≤ cutCost w (levelSet (cutState B w s t l) b)

private def foundCut (B : ℤ) (w : V × V → ℤ) (s t : V) : Finset V :=
  Finset.univ.filter fun v => ∃ j a, bestLevel B w s t j a ∧ a < cutState B w s t j v

private theorem foundCut_least (B : ℤ) (w : V × V → ℤ) (hw : ∀ e, 0 ≤ w e)
    {s t : V} (hst : s ≠ t) (hB : ∑ e, tieWeights w t e ≤ B) :
    IsLeastCut w s t (foundCut B w s t) := by
  obtain ⟨j, hj, a, ha, haD, hC⟩ := cutState_finds B w hw hst hB
  have admissible (l : ℕ) (b : ℤ) (hlb : candidate B w s t l b) :
      s ∈ levelSet (cutState B w s t l) b ∧ t ∉ levelSet (cutState B w s t l) b := by
    have hs := (cutState_bounds B w hst l s).1
    have ht := (cutState_bounds B w hst l t).2
    simp only [cutLower, cutUpper, if_pos rfl] at hs ht
    simp [levelSet, lt_of_lt_of_le hlb.2.2 hs, not_lt.mpr (ht.trans hlb.2.1)]
  have hmin (A : Finset V) (hs : s ∈ A) (ht : t ∉ A) :
      cutCost w (levelSet (cutState B w s t j) a) ≤ cutCost w A := by
    rcases hC.2.2 A hs ht with h | ⟨h, hc⟩
    · have hmul := mul_le_mul_of_nonneg_left (show cut w (levelSet (cutState B w s t j) a) + 1 ≤ cut w A by omega)
        (show 0 ≤ (Fintype.card V + 1 : ℤ) by positivity)
      rw [mul_add, mul_one] at hmul
      have := Finset.card_le_univ (levelSet (cutState B w s t j) a)
      dsimp [cutCost]
      omega
    · simp [cutCost, h, Finset.card_le_card hc]
  have hbest : bestLevel B w s t j a :=
    ⟨⟨hj, ha, haD⟩, fun l b hlb => hmin _ (admissible l b hlb).1 (admissible l b hlb).2⟩
  have heq : foundCut B w s t = levelSet (cutState B w s t j) a := by
    ext v
    simp only [foundCut, levelSet, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, fun hv => ⟨j, a, hbest, hv⟩⟩
    rintro ⟨l, b, hlb, hv⟩
    obtain ⟨hs, ht⟩ := admissible l b hlb.1
    have hL : IsLeastCut w s t (levelSet (cutState B w s t l) b) :=
      leastCut_of_min_cost _ hw hs ht (fun A hsA htA => (hlb.2 j a hbest.1).trans (hmin A hsA htA))
    have hle1 := leastCut_le hL hC.1 hC.2.1
    have hle2 := leastCut_le hC hs ht
    exact (Finset.mem_filter.mp (leastCut_subset hL hC.1 hC.2.1 (hle1.antisymm hle2)
      (by simp [levelSet, hv]))).2
  exact heq ▸ hC

private def incident (i : V) (e : V × V) : ℤ :=
  if e.1 = i ∨ e.2 = i then 1 else 0

private def degree (w : V × V → ℤ) (i : V) : ℤ :=
  ∑ e, w e * incident i e

private def tolerance (N : ℕ) : ℤ :=
  ((N : ℤ)^2 + 1) * ((N : ℤ) + (N : ℤ)^2)^2 + 1

private def scale (N : ℕ) : ℤ :=
  2 * (N + 1 : ℤ) * tolerance N

private def weightBound (N : ℕ) : ℤ :=
  (N : ℤ)^2 * ((N + 1 : ℤ) * scale N + 1)

private def valid (G : SimpleGraph V) (w : V × V → ℤ) : Prop :=
  ∀ e, 0 ≤ w e ∧ w e ≤ if G.Adj e.1 e.2 then scale (Fintype.card V) else 0

private theorem tolerance_pos (N : ℕ) : 0 < tolerance N := by unfold tolerance; positivity
private theorem scale_pos (N : ℕ) : 0 < scale N := by unfold scale; positivity [tolerance_pos N]

private theorem valid_cutBound {G : SimpleGraph V} {w : V × V → ℤ} (hw : valid G w) (t : V) :
    ∑ e, tieWeights w t e ≤ weightBound (Fintype.card V) := by
  let N := Fintype.card V
  have h (e : V × V) : w e ≤ scale N := by
    have := (hw e).2
    split at this <;> linarith [scale_pos N]
  have hlim : ∑ e, tieWeights w t e ≤ ∑ _ : V × V, ((N + 1 : ℤ) * scale N + 1) := by
    apply Finset.sum_le_sum
    intro e _
    unfold tieWeights
    exact add_le_add (mul_le_mul_of_nonneg_left (h e) (by positivity)) (by split <;> decide)
  simpa [N, weightBound, Fintype.card_prod, pow_two] using hlim

private def oversized (w : V × V → ℤ) (i : V) : Prop :=
  degree w i > scale (Fintype.card V) + tolerance (Fintype.card V)

private def cutSet (w : V × V → ℤ) (e : V × V) : Finset V :=
  foundCut (weightBound (Fintype.card V)) w e.1 e.2

private def undersized (w : V × V → ℤ) (e : V × V) : Prop :=
  e.1 ≠ e.2 ∧ Odd (cutSet w e).card ∧
    cut w (cutSet w e) < scale (Fintype.card V) - tolerance (Fintype.card V)

private def accepted (w : V × V → ℤ) : Prop :=
  (∀ i, ¬ oversized w i) ∧ (∀ e, ¬ undersized w e)

private theorem all_odd_cut_large (G : SimpleGraph V) {w : V × V → ℤ}
    (hw : valid G w) (hN : Even (Fintype.card V)) (ha : accepted w) (C : Finset V)
    (hC : Odd C.card) :
    scale (Fintype.card V) - tolerance (Fintype.card V) ≤ cut w C := by
  by_contra! hsmall
  let k := scale (Fintype.card V) - tolerance (Fintype.card V) - 1
  refine (Nat.not_odd_iff_even.mpr (least_odd_cut w (fun e => (hw e).1) hN k ?_ C (by dsimp [k]; omega))) hC
  intro s t A hA hsmall
  have hst : s ≠ t := fun h => hA.2.1 (h ▸ hA.1)
  have hL : IsLeastCut w s t (cutSet w (s, t)) :=
    foundCut_least _ _ (fun e => (hw e).1) hst (valid_cutBound hw t)
  have hle := leastCut_le hL hA.1 hA.2.1
  have hge := leastCut_le hA hL.1 hL.2.1
  have heq := hle.antisymm hge
  have he : cutSet w (s, t) = A := (leastCut_subset hL hA.1 hA.2.1 heq).antisymm
    (leastCut_subset hA hL.1 hL.2.1 heq.symm)
  apply Nat.not_odd_iff_even.mp
  intro ho
  exact ha.2 (s,t) ⟨hst, he ▸ ho, by simp only [he]; dsimp [k] at hsmall; omega⟩

private theorem accepted_has_matching (G : SimpleGraph V) {w : V × V → ℤ}
    (hw : valid G w) (hN : Even (Fintype.card V)) (ha : accepted w) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  apply SimpleGraph.tutte.mpr
  intro S hS
  let H := ((⊤ : G.Subgraph).deleteVerts S).coe
  let I := H.oddComponents.toFinset
  let P := S.toFinset
  let C := fun K : H.ConnectedComponent => K.supp.toFinset.image Subtype.val
  let N := Fintype.card V
  let D := scale N
  let K := tolerance N
  have hC (c : H.ConnectedComponent) (v : V) :
      v ∈ C c ↔ ∃ hv : v ∉ S, (⟨v, by simpa [H, SimpleGraph.Subgraph.deleteVerts_verts] using hv⟩ :
        ((⊤ : G.Subgraph).deleteVerts S).verts) ∈ c.supp := by
    simp only [C, Finset.mem_image, Set.mem_toFinset]
    constructor
    · rintro ⟨⟨v, hv⟩, hvc, rfl⟩
      exact ⟨by simpa [SimpleGraph.Subgraph.deleteVerts_verts] using hv, hvc⟩
    · rintro ⟨hv, hvc⟩
      exact ⟨_, hvc, rfl⟩
  have huniq (c d : H.ConnectedComponent) (v : V) (hc : v ∈ C c) (hd : v ∈ C d) : c = d := by
    obtain ⟨hv, hc⟩ := (hC c v).mp hc
    obtain ⟨_, hd⟩ := (hC d v).mp hd
    exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hc |>.symm.trans
      ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hd)
  have hcross (c : H.ConnectedComponent) (e : V × V) (he : G.Adj e.1 e.2)
      (hc : crosses (C c) e ≠ 0) :
      (e.1 ∈ C c ∧ e.2 ∈ S) ∨ (e.2 ∈ C c ∧ e.1 ∈ S) := by
    have adj_mem (x y : V) (hxy : G.Adj x y) (hx : x ∈ C c) (hy : y ∉ S) : y ∈ C c := by
      obtain ⟨hxS, hxc⟩ := (hC c x).mp hx
      apply (hC c y).mpr
      refine ⟨hy, ?_⟩
      apply (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
      refine Eq.trans ?_ ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hxc)
      apply SimpleGraph.ConnectedComponent.sound
      apply SimpleGraph.Adj.reachable
      apply SimpleGraph.Subgraph.coe_adj _ _ _ |>.mpr
      exact SimpleGraph.Subgraph.deleteVerts_adj.mpr ⟨by simp, hy, by simp, hxS, by simpa using hxy.symm⟩
    by_cases h1 : e.1 ∈ C c <;> by_cases h2 : e.2 ∈ C c
    · simp [crosses, h1, h2] at hc
    · exact Or.inl ⟨h1, by_contra fun hn => h2 (adj_mem _ _ he h1 hn)⟩
    · exact Or.inr ⟨h2, by_contra fun hn => h1 (adj_mem _ _ he.symm h2 hn)⟩
    · simp [crosses, h1, h2] at hc
  have hsum : ∑ c ∈ I, cut w (C c) ≤ ∑ v ∈ P, degree w v := by
    simp only [cut, degree]
    rw [Finset.sum_comm, Finset.sum_comm (s := P)]
    simp only [← Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    by_cases he : G.Adj e.1 e.2
    · apply mul_le_mul_of_nonneg_left _ (hw e).1
      by_cases hc : ∃ c ∈ I, crosses (C c) e ≠ 0
      · obtain ⟨c, hcI, hc⟩ := hc
        have hsingle (d : H.ConnectedComponent) (hd : d ≠ c) : crosses (C d) e = 0 := by
          by_contra hd'
          rcases hcross c e he hc with ⟨hca, hcb⟩ | ⟨hcb, hca⟩ <;>
            rcases hcross d e he hd' with ⟨hda, hdb⟩ | ⟨hdb, hda⟩
          · exact hd (huniq d c _ hda hca)
          · exact ((hC d _).mp hdb).choose hcb
          · exact ((hC d _).mp hda).choose hca
          · exact hd (huniq d c _ hdb hcb)
        rw [Finset.sum_eq_single c (fun d _ hd => hsingle d hd) (by simp [hcI])]
        have hl : crosses (C c) e ≤ 1 := by unfold crosses; split <;> decide
        have hr (v : V) (hv : v ∈ S) (hi : e.1 = v ∨ e.2 = v) :
            1 ≤ ∑ v ∈ P, incident v e := by
          have hvP : v ∈ P := by simpa [P]
          have := Finset.single_le_sum (f := fun v => incident v e)
            (fun v _ => by unfold incident; split <;> decide) hvP
          simpa [incident, hi] using this
        rcases hcross c e he hc with h | h
        · exact hl.trans (hr _ h.2 (Or.inr rfl))
        · exact hl.trans (hr _ h.2 (Or.inl rfl))
      · have hz : ∑ c ∈ I, crosses (C c) e = 0 :=
          Finset.sum_eq_zero fun c hi => by by_contra hne; exact hc ⟨c, hi, hne⟩
        rw [hz]
        exact Finset.sum_nonneg fun v _ => by unfold incident; split <;> decide
    · have he' := (hw e).2
      rw [if_neg he] at he'
      rw [(hw e).1.antisymm' he', zero_mul, zero_mul]
  have hlo : (I.card : ℤ) * (D-K) ≤ ∑ c ∈ I, cut w (C c) := by
    rw [show (I.card : ℤ) * (D-K) = ∑ _ ∈ I, (D-K) by simp [mul_sub]]
    apply Finset.sum_le_sum
    intro c hc
    apply all_odd_cut_large G hw hN ha (C c)
    change c ∈ H.oddComponents.toFinset at hc
    have hc' : c ∈ H.oddComponents := Set.mem_toFinset.mp hc
    change Odd c.supp.ncard at hc'
    dsimp [C]
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    rwa [← Set.ncard_eq_toFinset_card']
  have hhi : ∑ v ∈ P, degree w v ≤ (P.card : ℤ) * (D+K) := by
    rw [show (P.card : ℤ) * (D+K) = ∑ _ ∈ P, (D+K) by simp]
    exact Finset.sum_le_sum fun v _ => not_lt.mp (ha.1 v)
  have hpI : P.card + 1 ≤ I.card := by
    rw [Nat.add_one_le_iff]
    unfold SimpleGraph.IsTutteViolator at hS
    simpa only [P, I, H, ← Set.ncard_eq_toFinset_card'] using hS
  have hpN := Finset.card_le_univ P
  have hpos : 0 < K := tolerance_pos N
  have hD : D = 2 * (N + 1 : ℤ) * K := rfl
  have hnon : 0 ≤ D-K := by
    rw [hD]
    nlinarith [mul_nonneg (show 0 ≤ (N : ℤ) by positivity) hpos.le]
  have h1 := mul_le_mul_of_nonneg_right (show (P.card : ℤ) + 1 ≤ (I.card : ℤ) by exact_mod_cast hpI) hnon
  have h2 := hlo.trans (hsum.trans hhi)
  have h3 := mul_le_mul_of_nonneg_right (show (P.card : ℤ) ≤ N by exact_mod_cast hpN) hpos.le
  nlinarith

private def matchWeights {G : SimpleGraph V} (M : G.Subgraph) (e : V × V) : ℤ :=
  if M.Adj e.1 e.2 then (Fintype.card V + 1 : ℤ) * tolerance (Fintype.card V) else 0

private theorem matchWeights_valid {G : SimpleGraph V} (M : G.Subgraph) :
    valid G (matchWeights M) := by
  intro e
  have hh : 0 ≤ (Fintype.card V + 1 : ℤ) * tolerance (Fintype.card V) := by
    positivity [tolerance_pos (Fintype.card V)]
  have hs := scale_pos (Fintype.card V)
  by_cases he : M.Adj e.1 e.2
  · simp only [matchWeights, he, M.adj_sub he, if_true]
    exact ⟨hh, by unfold scale; linarith⟩
  · by_cases hg : G.Adj e.1 e.2 <;> simp [matchWeights, he, hg, hs.le]

private theorem matchWeights_degree {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsPerfectMatching) (i : V) :
    degree (matchWeights M) i = scale (Fintype.card V) := by
  obtain ⟨j, hj, hu⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM i
  have hne := (M.adj_sub hj).ne
  let z := (Fintype.card V + 1 : ℤ) * tolerance (Fintype.card V)
  have he (e : V × V) : matchWeights M e * incident i e =
      (if e = (i,j) then z else 0) + (if e = (j,i) then z else 0) := by
    by_cases h1 : e = (i,j)
    · subst e
      simp [matchWeights, incident, hj, hne, z]
    by_cases h2 : e = (j,i)
    · subst e
      simp [matchWeights, incident, hj.symm, hne.symm, z]
    simp only [h1, h2, if_false, add_zero]
    by_cases ha : M.Adj e.1 e.2
    · have hnot : ¬ (e.1 = i ∨ e.2 = i) := by
        rintro (h | h)
        · exact h1 (Prod.ext h (hu _ (h ▸ ha)))
        · exact h2 (Prod.ext (hu _ (h ▸ ha.symm)) h)
      simp [incident, hnot]
    · simp [matchWeights, ha]
  simp only [degree, he, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  unfold z scale
  ring

private theorem matchWeights_cut {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsPerfectMatching) (C : Finset V) (hC : Odd C.card) :
    scale (Fintype.card V) ≤ cut (matchWeights M) C := by
  have exists_cross : ∃ x ∈ C, ∃ y ∉ C, M.Adj x y := by
    by_contra! h
    let M' := M.induce (C : Set V)
    have hM' : M'.IsMatching := by
      intro v hv
      have hvC : v ∈ C := hv
      obtain ⟨y, hy, hu⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM v
      have hyC : y ∈ C := by by_contra hn; exact h v hvC y hn hy
      exact ⟨y, ⟨hvC, hyC, hy⟩, fun z hz => hu z hz.2.2⟩
    exact (Nat.not_odd_iff_even.mpr (by simpa [M'] using hM'.even_card)) hC
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_cross
  have hne := (M.adj_sub hxy).ne
  let E : Finset (V × V) := {(x,y),(y,x)}
  have hbound : ∑ e ∈ E, matchWeights M e * crosses C e ≤ cut (matchWeights M) C :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun e _ _ =>
      mul_nonneg (matchWeights_valid M e).1 (by unfold crosses; split <;> decide))
  have he : (x,y) ∉ ({(y,x)} : Finset (V × V)) := by simp [hne]
  simp [E, Finset.sum_insert he, matchWeights, crosses, hxy, hxy.symm, hx, hy] at hbound
  unfold scale
  linarith

private def bad (w : V × V → ℤ) : Finset (V ⊕ V × V) :=
  Finset.univ.filter fun a => a.elim (oversized w) (undersized w)

private def coefficient (w : V × V → ℤ) (a : V ⊕ V × V) (e : V × V) : ℤ :=
  a.elim (fun v => incident v e) (fun d => -crosses (cutSet w d) e)

private def gradient (w : V × V → ℤ) (e : V × V) : ℤ :=
  ∑ a ∈ bad w, coefficient w a e

private def gradBound (N : ℕ) : ℤ :=
  (N : ℤ) + (N : ℤ)^2

private theorem abs_gradient (w : V × V → ℤ) (e : V × V) :
    |gradient w e| ≤ gradBound (Fintype.card V) := by
  have hs : ∑ a ∈ bad w, |coefficient w a e| ≤ ∑ _ ∈ bad w, (1 : ℤ) := by
    apply Finset.sum_le_sum
    intro a _
    cases a <;> simp only [coefficient, Sum.elim_inl, Sum.elim_inr, abs_neg]
    · unfold incident; split <;> decide
    · unfold crosses; split <;> decide
  have hn := Finset.card_le_univ (bad w)
  rw [Fintype.card_sum, Fintype.card_prod] at hn
  refine (Finset.abs_sum_le_sum_abs ..).trans (hs.trans ?_)
  simpa [gradBound, pow_two] using (show ((bad w).card : ℤ) ≤ _ by exact_mod_cast hn)

private theorem dot_gradient {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsPerfectMatching)
    (w : V × V → ℤ) (hw : ¬ accepted w) :
    tolerance (Fintype.card V) + 1 ≤ dot (gradient w) (fun e => w e - matchWeights M e) := by
  let N := Fintype.card V
  have hb : (bad w).Nonempty := by
    by_contra! he
    apply hw
    have hd : bad w = ∅ := he
    constructor
    · intro v hv
      have : Sum.inl v ∈ bad w := by simp [bad, hv]
      simp [hd] at this
    · intro e he
      have : Sum.inr e ∈ bad w := by simp [bad, he]
      simp [hd] at this
  simp only [dot, gradient, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm (a : V ⊕ V × V) (ha : a ∈ bad w) :
      tolerance N + 1 ≤ ∑ e, coefficient w a e * (w e - matchWeights M e) := by
    have ha' := (Finset.mem_filter.mp ha).2
    cases a with
    | inl v =>
      change oversized w v at ha'
      simp only [coefficient, Sum.elim_inl, mul_comm (incident v _), sub_mul, Finset.sum_sub_distrib]
      change tolerance N + 1 ≤ degree w v - degree (matchWeights M) v
      rw [matchWeights_degree hM]
      unfold oversized at ha'
      dsimp [N]
      omega
    | inr d =>
      change undersized w d at ha'
      have hgood := matchWeights_cut hM (cutSet w d) ha'.2.1
      have hbad := ha'.2.2
      simp only [coefficient, Sum.elim_inr, neg_mul, mul_sub, neg_sub,
        mul_comm (crosses (cutSet w d) _), Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      rw [neg_sub_neg]
      change tolerance N + 1 ≤ cut (matchWeights M) (cutSet w d) - cut w (cutSet w d)
      dsimp [N]
      omega
  obtain ⟨a, ha⟩ := hb
  exact (hterm a ha).trans (Finset.single_le_sum (f := fun b => ∑ e, coefficient w b e * (w e - matchWeights M e))
    (fun b hb => by have := hterm b hb; linarith [tolerance_pos N]) ha)

private def matchingStep (G : SimpleGraph V) (w : V × V → ℤ) (e : V × V) : ℤ :=
  clip 0 (if G.Adj e.1 e.2 then scale (Fintype.card V) else 0) (w e - gradient w e)

private def matchingState (G : SimpleGraph V) (j : ℕ) : V × V → ℤ :=
  (matchingStep G)^[j] (fun _ => 0)

private def matchingRounds (N : ℕ) : ℕ :=
  N^2 * (scale N).toNat^2

private theorem matchingState_valid (G : SimpleGraph V) (j : ℕ) :
    valid G (matchingState G j) := by
  have h (e : V × V) : 0 ≤ (if G.Adj e.1 e.2 then scale (Fintype.card V) else 0) := by
    split <;> linarith [scale_pos (Fintype.card V)]
  intro e
  cases j with
  | zero => exact ⟨le_rfl, h e⟩
  | succ j =>
    simp only [matchingState, Function.iterate_succ_apply', matchingStep]
    exact clip_mem (h e) _

/-- An iterated integer-weight computation decides perfect matching using
degree violations and canonical odd-cut violations. -/
private theorem matching_decision (G : SimpleGraph V) :
    (Even (Fintype.card V) ∧ ∃ j ≤ matchingRounds (Fintype.card V),
      accepted (matchingState G j)) ↔ ∃ M : G.Subgraph, M.IsPerfectMatching := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hN, j, _, hj⟩
    exact accepted_has_matching G (matchingState_valid G j) hN hj
  rintro ⟨M, hM⟩
  refine ⟨hM.even_card, ?_⟩
  let N := Fintype.card V
  let w := matchingState G
  let q := matchWeights M
  let D := scale N
  let B := gradBound N
  have hN : Fintype.card (V × V) = N^2 := by simp [N, Fintype.card_prod, pow_two]
  have hR : (matchingRounds N : ℤ) = (Fintype.card (V × V) : ℤ) * D^2 := by
    simp [matchingRounds, D, Int.toNat_of_nonneg (scale_pos N).le, hN]
  have weakenValid {p : V × V → ℤ} (hp : valid G p) (e : V × V) : 0 ≤ p e ∧ p e ≤ D := by
    have hu := (hp e).2
    exact ⟨(hp e).1, le_trans hu (by split <;> linarith [scale_pos N])⟩
  have h0 : sqDist (w 0) q ≤ matchingRounds N := by
    rw [hR]
    exact distance_bounded _ _ _ (weakenValid (matchingState_valid G 0)) (weakenValid (matchWeights_valid M))
  apply exists_stage (fun j => sqDist (w j) q) _ h0
    (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (fun j => accepted (w j))
  intro j hj
  have hd := step_distance (fun _ => 0) (fun e : V × V => if G.Adj e.1 e.2 then D else 0)
    (w j) q (gradient (w j)) (matchWeights_valid M) (fun e => abs_gradient _ e)
  change sqDist (matchingStep G (w j)) q ≤ _ at hd
  rw [show matchingStep G (w j) = w (j+1) by simp [w, matchingState, Function.iterate_succ_apply']] at hd
  rw [hN] at hd
  push_cast at hd
  have hdot := dot_gradient hM (w j) hj
  change _ ≤ dot (gradient (w j)) (fun e => w j e - q e) at hdot
  have ht : tolerance (Fintype.card V) = (N : ℤ)^2 * B^2 + B^2 + 1 := by
    dsimp [tolerance, B, gradBound, N]
    ring
  change _ ≤ _ - _ + (N : ℤ)^2 * B^2 at hd
  have hsq : 0 ≤ B^2 := sq_nonneg _
  have hsqN : 0 ≤ (N : ℤ)^2 * B^2 := by positivity
  omega

/-- A fixed number of digits suffices for the matching iteration times on
nonempty graphs. -/
private theorem matchingRounds_bounded (n : ℕ) (hn : 0 < n) :
    matchingRounds n < (n+1)^64 := by
  let N := (n : ℤ)
  let b := N + 1
  have hN : 0 ≤ N := by positivity
  have hb : 2 ≤ b := by dsimp [b, N]; omega
  have hb0 : 0 ≤ b := by omega
  have hp (k : ℕ) : 1 ≤ b^k := one_le_pow₀ (by omega)
  have increase (k : ℕ) : b^k + 1 ≤ b^(k+1) := by
    have := hp k
    rw [pow_succ]
    nlinarith [mul_nonneg (show 0 ≤ b-2 by omega) (show 0 ≤ b^k by positivity)]
  have hn2 : N^2 ≤ b^2 := by gcongr; omega
  have h1 : N^2 + 1 ≤ b^2 := by dsimp [b]; nlinarith
  have h2 : N + N^2 ≤ b^2 := by dsimp [b]; nlinarith
  have htolerance : tolerance n ≤ b^7 := by
    change (N^2+1)*(N+N^2)^2+1 ≤ b^7
    have h : (N^2+1)*(N+N^2)^2 ≤ b^2*(b^2)^2 := by gcongr
    have he : b^2*(b^2)^2 = b^6 := by rw [← pow_mul, ← pow_add]
    rw [he] at h
    exact (add_le_add_left h 1).trans (increase 6)
  have hscale : scale n ≤ b^9 := by
    change 2*b*tolerance n ≤ b^9
    calc
      _ ≤ b*b*b^7 := by gcongr; exact (tolerance_pos n).le
      _ = _ := by rw [← pow_two, ← pow_add]
  have hmr : (matchingRounds n : ℤ) ≤ b^20 := by
    simp only [matchingRounds, Nat.cast_mul, Nat.cast_pow, Int.toNat_of_nonneg (scale_pos n).le]
    calc
      (N^2)*(scale n)^2 ≤ b^2*(b^9)^2 :=
        mul_le_mul hn2 (pow_le_pow_left₀ (scale_pos n).le hscale 2) (sq_nonneg _) (sq_nonneg _)
      _ = _ := by rw [← pow_mul, ← pow_add]
  have hl : b^20 < b^64 := pow_lt_pow_right₀ (show 1 < b by omega) (by decide)
  apply Int.ofNat_lt.mp
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, b, N] using hmr.trans_lt hl

end

end OMA.MatchingFPC

namespace OMA.MatchingFPC

open S_opg_fixed_point_logic_with_counting

noncomputable section

namespace Logic

abbrev Ren {α : Type} (Γ Γ' : List α) := ∀ {s}, Position s Γ → Position s Γ'

private def tabulate {α : Type} {Val : α → Type} :
    (Γ : List α) → (∀ {s}, Position s Γ → Val s) → Tuple Val Γ
  | [], _ => ()
  | _ :: Γ, f => (f .here, tabulate Γ (fun i => f (.there i)))

@[simp] private theorem get_tabulate {α : Type} {Val : α → Type} {Γ : List α}
    {s : α} (f : ∀ {s}, Position s Γ → Val s) (i : Position s Γ) :
    Tuple.get i (tabulate Γ f) = f i := by
  induction i with
  | here => rfl
  | there j ih => exact ih _

private theorem tuple_ext {α : Type} {Val : α → Type} {Γ : List α}
    {x y : Tuple Val Γ} (h : ∀ {s} (i : Position s Γ), Tuple.get i x = Tuple.get i y) :
    x = y := by
  induction Γ with
  | nil => exact Unit.ext _ _
  | cons s Γ ih =>
    exact Prod.ext (h .here) (ih (fun i => h (.there i)))

private def pull {α : Type} {Val : α → Type} {Γ Γ' : List α}
    (ρ : Ren Γ Γ') (x : Tuple Val Γ') : Tuple Val Γ :=
  tabulate Γ fun i => Tuple.get (ρ i) x

@[simp] private theorem get_pull {α : Type} {Val : α → Type} {Γ Γ' : List α}
    (ρ : Ren Γ Γ') (x : Tuple Val Γ') {s : α} (i : Position s Γ) :
    Tuple.get i (pull ρ x) = Tuple.get (ρ i) x :=
  get_tabulate _ i

private def lift {α : Type} {Γ Γ' : List α} {s : α} (ρ : Ren Γ Γ') :
    Ren (s :: Γ) (s :: Γ')
  | _, .here => .here
  | _, .there i => .there (ρ i)

private def extend {α : Type} {Γ Γ' : List α} (A : List α) (ρ : Ren Γ Γ') :
    Ren (A ++ Γ) (A ++ Γ') :=
  match A with
  | [] => ρ
  | _ :: A => lift (extend A ρ)

@[simp] private theorem pull_lift {α : Type} {Val : α → Type} {Γ Γ' : List α}
    (ρ : Ren Γ Γ') {s : α} (a : Val s) (x : Tuple Val Γ') :
    pull (lift (s := s) ρ) (show Tuple Val (s :: Γ') from (a, x)) =
      (show Tuple Val (s :: Γ) from (a, pull ρ x)) := rfl

@[simp] private theorem pull_extend {α : Type} {Val : α → Type} {Γ Γ' : List α}
    (A : List α) (ρ : Ren Γ Γ') (a : Tuple Val A) (x : Tuple Val Γ') :
    pull (extend A ρ) (Tuple.append A a x) = Tuple.append A a (pull ρ x) := by
  induction A with
  | nil => rfl
  | cons s A ih =>
    change pull (lift (extend A ρ)) (show Tuple Val (s :: A ++ Γ') from
      (a.1, Tuple.append A a.2 x)) = (a.1, Tuple.append A a.2 (pull ρ x))
    rw [pull_lift (extend A ρ) a.1 (Tuple.append A a.2 x), ih]

private def mapArgs {Γ Γ' : List VariableSort} (ρ : Ren Γ Γ') :
    (A : List VariableSort) → Tuple (fun s => Position s Γ) A →
      Tuple (fun s => Position s Γ') A
  | [], _ => ()
  | _ :: A, args => (ρ args.1, mapArgs ρ A args.2)

private theorem select_mapArgs {n : ℕ} {Γ Γ' : List VariableSort} (ρ : Ren Γ Γ')
    (A : List VariableSort) (args : Tuple (fun s => Position s Γ) A) (x : Assignment n Γ') :
    Tuple.select (Value := Value n) A (mapArgs ρ A args) x =
      Tuple.select (Value := Value n) A args (pull ρ x) := by
  induction A with
  | nil => rfl
  | cons _ A ih => simp only [mapArgs, Tuple.select, get_pull, ih]
                   rfl

private def rename {Γ Γ' : List VariableSort} {Δ Δ' : List (List VariableSort)}
    (ρ : Ren Γ Γ') (σ : Ren Δ Δ') : Formula Γ Δ → Formula Γ' Δ'
  | .equal x y => .equal (ρ x) (ρ y)
  | .edge x y => .edge (ρ x) (ρ y)
  | .numberLE x y => .numberLE (ρ x) (ρ y)
  | .relation r args => .relation (σ r) (mapArgs ρ _ args)
  | .neg body => .neg (rename ρ σ body)
  | .conj l r => .conj (rename ρ σ l) (rename ρ σ r)
  | .existsVar s body => .existsVar s (rename (lift ρ) σ body)
  | .countEq value body => .countEq (ρ value) (rename (lift ρ) σ body)
  | @Formula.ifp _ A _ body args => .ifp (rename (extend A ρ) (lift σ) body) (mapArgs ρ A args)

private theorem holds_rename {n : ℕ} (G : SimpleGraph (Fin n))
    {Γ : List VariableSort} {Δ : List (List VariableSort)} (φ : Formula Γ Δ)
    {Γ' : List VariableSort} {Δ' : List (List VariableSort)} (ρ : Ren Γ Γ') (σ : Ren Δ Δ')
    (x : Assignment n Γ') (r : RelationAssignment n Δ') :
    Holds G (rename ρ σ φ) x r ↔
      Holds G φ (pull (Val := Value n) ρ x) (pull (Val := fun A => Set (Assignment n A)) σ r) := by
  induction φ generalizing Γ' Δ' with
  | equal a b => simp [rename, Holds]
  | edge a b => simp [rename, Holds]
  | numberLE a b => simp [rename, Holds]
  | relation a b => simp [rename, Holds, select_mapArgs]
  | neg a ih => simp only [rename, Holds, ih]
  | conj a b iha ihb => simp only [rename, Holds, iha, ihb]
  | existsVar s f ih =>
    simp only [rename, Holds]
    apply exists_congr
    intro v
    exact ih (lift ρ) σ (v, x) r
  | countEq a f ih =>
    simp only [rename, Holds, get_pull]
    have h : (fun v : Fin n => Holds G (rename (lift ρ) σ f) (v, x) r) =
        (fun v : Fin n => Holds G f (v, pull (Val := Value n) ρ x)
          (pull (Val := fun A => Set (Assignment n A)) σ r)) := by
      funext v
      exact propext (ih (lift ρ) σ (v, x) r)
    rw [h]
  | @ifp _ A _ body args ih =>
    simp only [rename, Holds, select_mapArgs]
    have h :
        (fun R : Set (Assignment n A) => R ∪ {a |
          Holds G (rename (extend A ρ) (lift σ) body) (Tuple.append A a x) (R,r)}) =
        (fun R : Set (Assignment n A) => R ∪ {a |
          Holds G body (Tuple.append A a (pull ρ x))
            (R, pull (Val := fun A => Set (Assignment n A)) σ r)}) := by
      funext R
      congr 1
      apply Set.ext
      intro a
      have hh := ih (extend A ρ) (lift σ) (Tuple.append A a x) (R, r)
      rw [pull_extend] at hh
      exact hh
    rw [h]

private def existsBlock {Γ : List VariableSort} {Δ : List (List VariableSort)} :
    (A : List VariableSort) → Formula (A ++ Γ) Δ → Formula Γ Δ
  | [], f => f
  | s :: A, f => existsBlock A (.existsVar s f)

private theorem holds_existsBlock {n : ℕ} (G : SimpleGraph (Fin n)) {Γ : List VariableSort}
    {Δ : List (List VariableSort)} (A : List VariableSort) (f : Formula (A ++ Γ) Δ)
    (env : Assignment n Γ) (rels : RelationAssignment n Δ) :
    Holds G (existsBlock A f) env rels ↔
      ∃ a : Assignment n A, Holds G f (Tuple.append A a env) rels := by
  induction A with
  | nil =>
    constructor
    · exact fun h => ⟨(), h⟩
    · rintro ⟨_, h⟩
      exact h
  | cons s A ih =>
    rw [existsBlock, ih]
    constructor
    · rintro ⟨a, h⟩
      obtain ⟨v, hv⟩ := h
      exact ⟨(v,a), hv⟩
    · rintro ⟨⟨v,a⟩, h⟩
      exact ⟨a, v, h⟩

private def leftPos {α : Type} {A Γ : List α} : Ren A (A ++ Γ)
  | _, .here => .here
  | _, .there i => .there (leftPos i)

private def rightPos {α : Type} {Γ : List α} (A : List α) : Ren Γ (A ++ Γ) :=
  match A with
  | [] => id
  | _ :: A => fun i => .there (rightPos A i)

private theorem get_leftPos {α : Type} {Val : α → Type} {A Γ : List α}
    (a : Tuple Val A) (env : Tuple Val Γ) {s : α} (i : Position s A) :
    Tuple.get (leftPos i) (Tuple.append A a env) = Tuple.get i a := by
  induction i with
  | here => rfl
  | there j ih => exact ih a.2

private theorem get_rightPos {α : Type} {Val : α → Type} {Γ : List α}
    (A : List α) (a : Tuple Val A) (env : Tuple Val Γ) {s : α} (i : Position s Γ) :
    Tuple.get (rightPos A i) (Tuple.append A a env) = Tuple.get i env := by
  induction A with
  | nil => rfl
  | cons _ A ih => exact ih a.2

private theorem pull_leftPos {α : Type} {Val : α → Type} {A Γ : List α}
    (a : Tuple Val A) (env : Tuple Val Γ) : pull leftPos (Tuple.append A a env) = a := by
  apply tuple_ext
  intro s i
  rw [get_pull]
  exact get_leftPos a env i

private theorem pull_rightPos {α : Type} {Val : α → Type} {Γ : List α}
    (A : List α) (a : Tuple Val A) (env : Tuple Val Γ) :
    pull (rightPos A) (Tuple.append A a env) = env := by
  apply tuple_ext
  intro s i
  rw [get_pull]
  exact get_rightPos A a env i

private def splitTuple {α : Type} {Val : α → Type} {Γ : List α} (A : List α)
    (x : Tuple Val (A ++ Γ)) : Tuple Val A × Tuple Val Γ :=
  (pull leftPos x, pull (rightPos A) x)

private theorem append_split {α : Type} {Val : α → Type} {Γ : List α} (A : List α)
    (x : Tuple Val (A ++ Γ)) :
    Tuple.append A (splitTuple A x).1 (splitTuple A x).2 = x := by
  induction A with
  | nil =>
    apply tuple_ext
    intro s i
    exact get_pull (fun i => i) x i
  | cons _ A ih =>
    exact Prod.ext rfl (ih x.2)

private theorem select_tabulate {n : ℕ} {Γ : List VariableSort} (A : List VariableSort)
    (ρ : Ren A Γ) (x : Assignment n Γ) :
    Tuple.select (Value := Value n) A (tabulate A ρ) x = pull ρ x := by
  induction A with
  | nil => rfl
  | cons _ A ih => exact Prod.ext rfl (ih (fun i => ρ (.there i)))

private def numberCtx (k : ℕ) : List VariableSort := List.replicate k .number

private def wordEquiv (n : ℕ) : (k : ℕ) → Assignment n (numberCtx k) ≃ Fin ((n+1)^k)
  | 0 => finOneEquiv.symm
  | k+1 =>
      (Equiv.prodCongr (Equiv.refl (Fin (n+1))) (wordEquiv n k)).trans
        (finProdFinEquiv.trans (finCongr (by rw [pow_succ'])))

private abbrev word {n : ℕ} (k : ℕ) (x : Assignment n (numberCtx k)) : ℕ :=
  (wordEquiv n k x).val

private abbrev ModelPred (Γ : List VariableSort) (Δ : List (List VariableSort)) :=
  ∀ {n : ℕ}, SimpleGraph (Fin n) → Assignment n Γ → RelationAssignment n Δ → Prop

private def Definable {Γ : List VariableSort} {Δ : List (List VariableSort)}
    (p : ModelPred Γ Δ) : Prop :=
  ∃ f : Formula Γ Δ, ∀ {n : ℕ} (G : SimpleGraph (Fin n)) x r, Holds G f x r ↔ p G x r

namespace Definable

variable {Γ Γ' : List VariableSort} {Δ Δ' : List (List VariableSort)}
variable {p q : ModelPred Γ Δ}

private theorem ofFormula (f : Formula Γ Δ) : Definable (fun G x r => Holds G f x r) :=
  ⟨f, fun _ _ _ => Iff.rfl⟩

private theorem congr (hp : Definable p)
    (h : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) x r, p G x r ↔ q G x r) : Definable q := by
  obtain ⟨f, hf⟩ := hp
  exact ⟨f, fun G x r => (hf G x r).trans (h G x r)⟩

private theorem false : Definable (Γ := Γ) (Δ := Δ) (fun _ _ _ => False) :=
  ⟨.neg (.existsVar .number (.equal .here .here)), by
    intro n G x r
    simp only [Holds, eq_self, iff_false, not_not]
    exact ⟨(0 : Fin (n+1)), trivial⟩⟩

private theorem not (hp : Definable p) : Definable (fun G x r => ¬ p G x r) := by
  obtain ⟨f, hf⟩ := hp
  exact ⟨.neg f, fun G x r => (hf G x r).not⟩

private theorem and (hp : Definable p) (hq : Definable q) :
    Definable (fun G x r => p G x r ∧ q G x r) := by
  obtain ⟨f, hf⟩ := hp
  obtain ⟨g, hg⟩ := hq
  exact ⟨.conj f g, fun G x r => and_congr (hf G x r) (hg G x r)⟩

private theorem or (hp : Definable p) (hq : Definable q) :
    Definable (fun G x r => p G x r ∨ q G x r) :=
  (hp.not.and hq.not).not.congr (by intro; tauto)

private theorem eq {s : VariableSort} (a b : Position s Γ) :
    Definable (Δ := Δ) (fun {n} _ x _ => Tuple.get (Value := Value n) a x = Tuple.get b x) :=
  ⟨.equal a b, fun _ _ _ => Iff.rfl⟩

private theorem numLE (a b : Position .number Γ) :
    Definable (Δ := Δ) (fun {n} _ x _ =>
      (Tuple.get (Value := Value n) (a := .number) a x).val ≤ (Tuple.get (Value := Value n) (a := .number) b x).val) :=
  ⟨.numberLE a b, fun _ _ _ => Iff.rfl⟩

private theorem edge (a b : Position .vertex Γ) :
    Definable (Δ := Δ) (fun {n} G x _ => G.Adj (Tuple.get (Value := Value n) (a := .vertex) a x)
      (Tuple.get (Value := Value n) (a := .vertex) b x)) :=
  ⟨.edge a b, fun _ _ _ => Iff.rfl⟩

private theorem subst (hp : Definable p) (ρ : Ren Γ Γ') (σ : Ren Δ Δ') :
    Definable (fun {n} G x r => p G (pull (Val := Value n) ρ x)
      (pull (Val := fun A => Set (Assignment n A)) σ r)) := by
  obtain ⟨f, hf⟩ := hp
  exact ⟨rename ρ σ f, fun G x r => (holds_rename G f ρ σ x r).trans (hf G _ _)⟩

private theorem existsTuple {A : List VariableSort} {p : ModelPred (A ++ Γ) Δ}
    (hp : Definable p) : Definable (fun {n} G x r =>
      ∃ a : Assignment n A, p G (Tuple.append A a x) r) := by
  obtain ⟨f, hf⟩ := hp
  refine ⟨existsBlock A f, fun G x r => (holds_existsBlock G A f x r).trans ?_⟩
  exact exists_congr fun a => hf G (Tuple.append A a x) r

private theorem countEq {p : ModelPred (.vertex :: Γ) Δ} (hp : Definable p)
    (a : Position .number Γ) : Definable (fun {n} G x r =>
      Nat.card {v : Fin n // p G (v, x) r} = (Tuple.get (Value := Value n) (a := .number) a x).val) := by
  obtain ⟨f, hf⟩ := hp
  refine ⟨.countEq a f, fun G x r => ?_⟩
  simp only [Holds]
  have h : Nat.card {v : Fin _ // Holds G f (v, x) r} = Nat.card {v : Fin _ // p G (v, x) r} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun v => hf G (v,x) r))
  exact congrArg (· = _) h |>.to_iff

private theorem relation {A : List VariableSort} (R : Position A Δ) (ρ : Ren A Γ) :
    Definable (fun {n} _ x r => pull (Val := Value n) ρ x ∈ Tuple.get R r) :=
  ⟨.relation R (tabulate A ρ), fun _ _ _ => by simp only [Holds, select_tabulate]⟩

private theorem ifp {A : List VariableSort} {p : ModelPred (A ++ Γ) (A :: Δ)}
    (hp : Definable p) (ρ : Ren A Γ) : Definable (fun {n} G x r =>
      pull (Val := Value n) ρ x ∈
        (fun R : Set (Assignment n A) => R ∪ {a | p G (Tuple.append A a x) (R,r)})^[(n+1)^A.length] ∅) := by
  obtain ⟨f, hf⟩ := hp
  refine ⟨.ifp f (tabulate A ρ), fun {n} G x r => ?_⟩
  simp only [Holds, select_tabulate]
  have h :
      (fun R : Set (Assignment n A) => R ∪ {a | Holds G f (Tuple.append A a x) (R,r)}) =
      (fun R : Set (Assignment n A) => R ∪ {a | p G (Tuple.append A a x) (R,r)}) := by
    funext R
    congr 1
    exact Set.ext fun a => hf G _ _
  rw [h]

end Definable

private def wordPrefix {n : ℕ} {k : ℕ} {A : List VariableSort}
    (rows : ℕ → Set (Assignment n A)) (i : ℕ) : Set (Assignment n (numberCtx k ++ A)) :=
  {z | let ta := splitTuple (numberCtx k) z
       word k ta.1 < i ∧ ta.2 ∈ rows (word k ta.1)}

private theorem wordPrefix_start {n k : ℕ} {A : List VariableSort}
    (rows : ℕ → Set (Assignment n A)) :
    wordPrefix (k := k) rows 0 = ∅ := by
  ext z
  simp [wordPrefix]

/-- A fixed point stores every row of a deterministic computation. The body may write an
entry only when its timestamp is zero or its predecessor row is available. -/
private theorem Definable.timed {Γ : List VariableSort} {Δ : List (List VariableSort)}
    (k : ℕ) (A : List VariableSort) (ρ : Ren (numberCtx k ++ A) Γ)
    (rows : ∀ {n : ℕ}, SimpleGraph (Fin n) → Assignment n Γ → RelationAssignment n Δ →
      ℕ → Set (Assignment n A))
    {p : ModelPred ((numberCtx k ++ A) ++ Γ) ((numberCtx k ++ A) :: Δ)}
    (hp : Definable p)
    (hstep : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) x r j
        (z : Assignment n (numberCtx k ++ A)),
      let ta := splitTuple (numberCtx k) z
      p G (Tuple.append (numberCtx k ++ A) z x) (wordPrefix (rows G x r) j,r) ↔
        word k ta.1 ≤ j ∧ ta.2 ∈ rows G x r (word k ta.1)) :
    Definable (fun {n} G x r =>
      let ta := splitTuple (numberCtx k) (pull (Val := Value n) ρ x)
      ta.2 ∈ rows G x r (word k ta.1)) := by
  apply (hp.ifp ρ).congr
  intro n G x r
  let T := numberCtx k ++ A
  let F := fun R : Set (Assignment n T) => R ∪ {z | p G (Tuple.append T z x) (R,r)}
  have hprefix (i : ℕ) : (F^[i]) ∅ = wordPrefix (k := k) (rows G x r) i := by
    induction i with
    | zero => exact (wordPrefix_start (rows G x r)).symm
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih]
      ext z
      change (_ ∨ p G (Tuple.append T z x) _) ↔ _
      have h := hstep G x r i z
      dsimp only at h
      constructor
      · rintro (⟨ht, hz⟩ | he)
        · exact ⟨by omega, hz⟩
        · obtain ⟨ht, hz⟩ := h.mp he
          exact ⟨by omega, hz⟩
      · rintro ⟨ht, hz⟩
        exact Or.inr (h.mpr ⟨by omega, hz⟩)
  change _ ∈ (F^[((n+1)^T.length)]) ∅ ↔ _
  rw [hprefix]
  have hlen : k ≤ T.length := by simp [T, numberCtx]
  have hb : (n+1)^k ≤ (n+1)^T.length := Nat.pow_le_pow_right (by omega) hlen
  have hw := (wordEquiv n k (splitTuple (numberCtx k) (pull (Val := Value n) ρ x)).1).isLt
  exact ⟨And.right, fun hz => ⟨hw.trans_le hb, hz⟩⟩

private theorem pull_comp {α : Type} {Val : α → Type} {A B C : List α}
    (ρ : Ren A B) (σ : Ren B C) (x : Tuple Val C) :
    pull (fun i => σ (ρ i)) x = pull ρ (pull σ x) := by
  apply tuple_ext
  intro s i
  simp only [get_pull]

private theorem pull_through_left {α : Type} {Val : α → Type} {A B C : List α}
    (ρ : Ren A B) (a : Tuple Val B) (x : Tuple Val C) :
    pull (fun i => leftPos (ρ i)) (Tuple.append B a x) = pull ρ a := by
  rw [pull_comp ρ leftPos]
  exact congrArg (pull ρ) (pull_leftPos a x)

private theorem pull_through_right {α : Type} {Val : α → Type} {A B C : List α}
    (ρ : Ren A C) (a : Tuple Val B) (x : Tuple Val C) :
    pull (fun i => rightPos B (ρ i)) (Tuple.append B a x) = pull ρ x := by
  rw [pull_comp ρ (rightPos B)]
  exact congrArg (pull ρ) (pull_rightPos B a x)

private theorem pull_append {α : Type} {Val : α → Type} {A Γ : List α} (z : Tuple Val A)
    (x : Tuple Val Γ) :
    splitTuple A (Tuple.append A z x) = (z,x) :=
  Prod.ext (pull_leftPos z x) (pull_rightPos A z x)

private theorem word_succ_val {n k : ℕ} (a : Assignment n (numberCtx (k+1))) :
    word (k+1) a = word k a.2 + ((n+1)^k) * a.1.val := rfl

variable {Γ : List VariableSort} {Δ : List (List VariableSort)}

private theorem Definable.wordLT (k : ℕ) (a b : Ren (numberCtx k) Γ) :
    Definable (Δ := Δ) (fun {n} _ x _ =>
      word k (pull (Val := Value n) a x) < word k (pull (Val := Value n) b x)) := by
  induction k with
  | zero =>
    apply Definable.false.congr
    intro n G x r
    have hb : word 0 (pull (Val := Value n) b x) < 1 := (wordEquiv n 0 _).isLt
    exact ⟨False.elim, fun h => by omega⟩
  | succ k ih =>
    let a₀ := a Position.here
    let b₀ := b Position.here
    let a' : Ren (numberCtx k) Γ := fun i => a (.there i)
    let b' : Ren (numberCtx k) Γ := fun i => b (.there i)
    apply ((Definable.numLE b₀ a₀).not.or ((Definable.eq a₀ b₀).and (ih a' b'))).congr
    intro n G x r
    rw [word_succ_val, word_succ_val]
    let m := (n+1)^k
    let x₀ := Tuple.get (Value := Value n) (a := .number) a₀ x
    let y₀ := Tuple.get (Value := Value n) (a := .number) b₀ x
    let X := word k (pull (Val := Value n) a' x)
    let Y := word k (pull (Val := Value n) b' x)
    change (¬ y₀.val ≤ x₀.val ∨ x₀ = y₀ ∧ X < Y) ↔ X + m * x₀.val < Y + m * y₀.val
    have hX : X < m := (wordEquiv n k _).isLt
    have hY : Y < m := (wordEquiv n k _).isLt
    rcases lt_trichotomy x₀.val y₀.val with h | h | h
    · have h' := Nat.mul_le_mul_left m (show x₀.val + 1 ≤ y₀.val by omega)
      rw [Nat.mul_add, Nat.mul_one] at h'
      constructor
      · intro _
        omega
      · intro _
        exact Or.inl (not_le.mpr h)
    · have h' : x₀ = y₀ := Fin.ext h
      simp [h']
    · have h' := Nat.mul_le_mul_left m (show y₀.val + 1 ≤ x₀.val by omega)
      have hxy : x₀ ≠ y₀ := fun he => h.ne (congrArg Fin.val he.symm)
      rw [Nat.mul_add, Nat.mul_one] at h'
      constructor
      · rintro (hn | ⟨he,_⟩)
        · exact (hn h.le).elim
        · exact (hxy he).elim
      · intro he
        omega

private theorem Definable.wordLE (k : ℕ) (a b : Ren (numberCtx k) Γ) :
    Definable (Δ := Δ) (fun {n} _ x _ =>
      word k (pull (Val := Value n) a x) ≤ word k (pull (Val := Value n) b x)) :=
  (Definable.wordLT k b a).not.congr (by intro n G x r; exact not_lt)

private theorem Definable.wordEq (k : ℕ) (a b : Ren (numberCtx k) Γ) :
    Definable (Δ := Δ) (fun {n} _ x _ =>
      word k (pull (Val := Value n) a x) = word k (pull (Val := Value n) b x)) :=
  ((Definable.wordLE k a b).and (Definable.wordLE k b a)).congr (by intro n G x r; omega)

private theorem Definable.wordZero (k : ℕ) (a : Ren (numberCtx k) Γ) :
    Definable (Δ := Δ) (fun {n} _ x _ => word k (pull (Val := Value n) a x) = 0) := by
  let wk : Ren (numberCtx k) (numberCtx k ++ Γ) := fun i => rightPos _ (a i)
  apply (Definable.existsTuple (A := numberCtx k) (Definable.wordLT k leftPos wk)).not.congr
  intro n G x r
  simp only [wk, pull_leftPos, pull_comp a (rightPos (numberCtx k)), pull_rightPos]
  constructor
  · intro hn
    by_contra he
    have hbase : 0 < (n+1)^k := by positivity
    have hz : word k ((wordEquiv n k).symm ⟨0,hbase⟩) = 0 :=
      congrArg Fin.val ((wordEquiv n k).apply_symm_apply _)
    exact hn ⟨(wordEquiv n k).symm ⟨0,hbase⟩, by omega⟩
  · rintro h ⟨b, hb⟩
    omega

private theorem Definable.wordNext (k : ℕ) (a b : Ren (numberCtx k) Γ) :
    Definable (Δ := Δ) (fun {n} _ x _ =>
      word k (pull (Val := Value n) a x) + 1 = word k (pull (Val := Value n) b x)) := by
  let az : Ren (numberCtx k) (numberCtx k ++ Γ) := fun i => rightPos _ (a i)
  let bz : Ren (numberCtx k) (numberCtx k ++ Γ) := fun i => rightPos _ (b i)
  apply ((Definable.wordLT k a b).and
    (Definable.existsTuple (A := numberCtx k)
      ((Definable.wordLT k az leftPos).and (Definable.wordLT k leftPos bz))).not).congr
  intro n G x r
  simp only [az, bz, pull_leftPos, pull_comp a (rightPos (numberCtx k)),
    pull_comp b (rightPos (numberCtx k)), pull_rightPos]
  constructor
  · rintro ⟨hab, hn⟩
    by_contra hne
    let j := word k (pull (Val := Value n) a x) + 1
    have hb : word k (pull (Val := Value n) b x) < (n+1)^k :=
      (wordEquiv n k (pull (Val := Value n) b x)).isLt
    have hj : j < (n+1)^k := by dsimp [j]; omega
    have hz : word k ((wordEquiv n k).symm ⟨j,hj⟩) = j :=
      congrArg Fin.val ((wordEquiv n k).apply_symm_apply _)
    refine hn ⟨(wordEquiv n k).symm ⟨j,hj⟩, ?_, ?_⟩
    · rw [hz]; exact Nat.lt_succ_self _
    · rw [hz]; dsimp [j]; omega
  · intro h
    exact ⟨by omega, fun ⟨_, _, _⟩ => by omega⟩

private def appendRen {α : Type} {Γ : List α} :
    (A : List α) → {B : List α} → Ren A Γ → Ren B Γ → Ren (A ++ B) Γ
  | [], _, _, σ => σ
  | _ :: A, _, ρ, σ => fun i =>
    match i with
    | .here => ρ .here
    | .there i => appendRen A (fun j => ρ (.there j)) σ i

private theorem pull_appendRen {α : Type} {Val : α → Type} {A B Γ : List α}
    (ρ : Ren A Γ) (σ : Ren B Γ) (x : Tuple Val Γ) :
    pull (appendRen A ρ σ) x = Tuple.append A (pull ρ x) (pull σ x) := by
  induction A with
  | nil => rfl
  | cons _ A ih => exact Prod.ext rfl (ih (fun i => ρ (.there i)))

private theorem word_surj {n k j : ℕ} (hj : j < (n+1)^k) :
    ∃ a : Assignment n (numberCtx k), word k a = j :=
  ⟨(wordEquiv n k).symm ⟨j,hj⟩, congrArg Fin.val ((wordEquiv n k).apply_symm_apply _)⟩

private theorem Definable.wordFold (k : ℕ) (b c : Ren (numberCtx k) Γ)
    (F : ∀ {n : ℕ}, SimpleGraph (Fin n) → Assignment n Γ → RelationAssignment n Δ → ℕ → ℕ)
    (hmono : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) x r j, F G x r j ≤ F G x r (j+1))
    (base : ∀ {n : ℕ}, SimpleGraph (Fin n) → Assignment n Γ → RelationAssignment n Δ →
      ℕ → Prop)
    (update : ∀ {n : ℕ}, SimpleGraph (Fin n) → Assignment n Γ → RelationAssignment n Δ →
      ℕ → ℕ → ℕ → Prop)
    (hbase : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) x r z, base G x r z ↔ z = F G x r 0)
    (hupdate : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) x r j z,
      z < (n+1)^k → (update G x r j (F G x r j) z ↔ z = F G x r (j+1)))
    (hb : ∀ {Θ : List VariableSort} {Ξ : List (List VariableSort)}
        (ρ : Ren Γ Θ) (σ : Ren Δ Ξ) (z : Ren (numberCtx k) Θ),
      Definable (fun {n} G x r => base G (pull (Val := Value n) ρ x) (pull σ r)
        (word k (pull z x))))
    (hu : ∀ {Θ : List VariableSort} {Ξ : List (List VariableSort)}
        (ρ : Ren Γ Θ) (σ : Ren Δ Ξ) (j y z : Ren (numberCtx k) Θ),
      Definable (fun {n} G x r => update G (pull (Val := Value n) ρ x) (pull σ r)
        (word k (pull j x)) (word k (pull y x)) (word k (pull z x)))) :
    Definable (fun {n} G x r => word k (pull (Val := Value n) c x) =
      F G x r (word k (pull (Val := Value n) b x))) := by
  let W := numberCtx k
  let T := W ++ W
  let t : Ren W (T ++ Γ) := fun i => leftPos (leftPos i)
  let z : Ren W (T ++ Γ) := fun i => leftPos (rightPos W i)
  let p : Ren Γ (T ++ Γ) := rightPos T
  let t' : Ren W (T ++ (T ++ Γ)) := fun i => leftPos (leftPos i)
  let y' : Ren W (T ++ (T ++ Γ)) := fun i => leftPos (rightPos W i)
  let t₁ : Ren W (T ++ (T ++ Γ)) := fun i => rightPos T (t i)
  let z₁ : Ren W (T ++ (T ++ Γ)) := fun i => rightPos T (z i)
  let p₁ : Ren Γ (T ++ (T ++ Γ)) := fun i => rightPos T (p i)
  let rows := fun {n : ℕ} (G : SimpleGraph (Fin n)) (x : Assignment n Γ)
      (r : RelationAssignment n Δ) (j : ℕ) => {v : Assignment n W | word k v = F G x r j}
  apply (Definable.timed k W (appendRen W b c) rows
    (((Definable.wordZero k t).and (hb p (fun i => .there i) z)).or
      (Definable.existsTuple (A := T)
        (((Definable.wordNext k t' t₁).and
          (Definable.relation Position.here (leftPos (Γ := T ++ Γ)))).and
          (hu p₁ (fun i => .there i) t' y' z₁)))) ?_).congr
  swap
  · intro n G x r j u
    generalize hg : splitTuple W u = ux
    have he : u = Tuple.append W ux.1 ux.2 := by rw [← hg]; exact (append_split W u).symm
    rw [he]
    have hr : pull (Val := fun A => Set (Assignment n A)) (fun i => Position.there i)
        (show RelationAssignment n (T :: Δ) from (wordPrefix (rows G x r) j,r)) = r :=
      pull_rightPos [T] (wordPrefix (rows G x r) j, ()) r
    have pt (a : Assignment n T) (v : Assignment n Γ) :
        pull (Val := Value n) t (Tuple.append (numberCtx k ++ W) a v) = (splitTuple W a).1 :=
      pull_through_left leftPos a v
    have pz (a : Assignment n T) (v : Assignment n Γ) :
        pull (Val := Value n) z (Tuple.append (numberCtx k ++ W) a v) = (splitTuple W a).2 :=
      pull_through_left (rightPos W) a v
    have pp (a : Assignment n T) (v : Assignment n Γ) :
        pull (Val := Value n) p (Tuple.append (numberCtx k ++ W) a v) = v := pull_rightPos T a v
    have pt' (a : Assignment n T) (v : Assignment n (T ++ Γ)) :
        pull (Val := Value n) t' (Tuple.append T a v) = (splitTuple W a).1 :=
      pull_through_left leftPos a v
    have py' (a : Assignment n T) (v : Assignment n (T ++ Γ)) :
        pull (Val := Value n) y' (Tuple.append T a v) = (splitTuple W a).2 :=
      pull_through_left (rightPos W) a v
    have pt₁ (a : Assignment n T) (v : Assignment n (T ++ Γ)) :
        pull (Val := Value n) t₁ (Tuple.append T a v) = pull t v :=
      pull_through_right t a v
    have pz₁ (a : Assignment n T) (v : Assignment n (T ++ Γ)) :
        pull (Val := Value n) z₁ (Tuple.append T a v) = pull z v :=
      pull_through_right z a v
    have pp₁ (a : Assignment n T) (v : Assignment n (T ++ Γ)) :
        pull (Val := Value n) p₁ (Tuple.append T a v) = pull p v :=
      pull_through_right p a v
    simp only [pt, pz, pp, pt', py', pt₁, pz₁, pp₁, pull_leftPos, hr, Tuple.get, rows, Set.mem_ofPred_eq]
    have hsplit : splitTuple W (Tuple.append W ux.1 ux.2) = ux := by rw [← he]; exact hg
    try simp only [hsplit]
    change ((word k ux.1 = 0 ∧ base G x r (word k ux.2)) ∨
      ∃ a : Assignment n T, (word k (splitTuple W a).1 + 1 = word k ux.1 ∧
        a ∈ wordPrefix (rows G x r) j) ∧ update G x r (word k (splitTuple W a).1)
          (word k (splitTuple W a).2) (word k ux.2)) ↔
      word k ux.1 ≤ j ∧ word k ux.2 = F G x r (word k ux.1)
    have hw₁ : word k ux.1 < (n+1)^k := (wordEquiv n k _).isLt
    have hw₂ : word k ux.2 < (n+1)^k := (wordEquiv n k _).isLt
    constructor
    · rintro (⟨ht,hz⟩ | ⟨a, ⟨ht, ha⟩, hz⟩)
      · exact ⟨by omega, by rw [ht]; exact (hbase G x r _).mp hz⟩
      · change word k (splitTuple W a).1 < j ∧
          word k (splitTuple W a).2 = F G x r (word k (splitTuple W a).1) at ha
        rcases ha with ⟨ha, hey⟩
        rw [hey] at hz
        exact ⟨by omega, ht ▸ (hupdate G x r _ _ hw₂).mp hz⟩
    · rintro ⟨ht,hz⟩
      by_cases ht0 : word k ux.1 = 0
      · exact Or.inl ⟨ht0, (hbase G x r _).mpr (ht0 ▸ hz)⟩
      right
      let l := word k ux.1 - 1
      have hl : l+1 = word k ux.1 := by dsimp [l]; omega
      obtain ⟨j', hj'⟩ := word_surj (n := n) (k := k) (j := l) (by omega)
      have hy : F G x r l < (n+1)^k := by
        have h := hmono G x r l
        rw [hl, ← hz] at h
        exact h.trans_lt hw₂
      obtain ⟨y, hy'⟩ := word_surj hy
      have hs : splitTuple W (Tuple.append W j' y) = (j',y) := pull_append j' y
      refine ⟨Tuple.append W j' y, ⟨?_, ?_⟩, ?_⟩
      · rw [hs]; exact hj' ▸ hl
      · change word k (splitTuple W (Tuple.append W j' y)).1 < j ∧
          word k (splitTuple W (Tuple.append W j' y)).2 =
            F G x r (word k (splitTuple W (Tuple.append W j' y)).1)
        rw [hs]
        exact ⟨by dsimp only; omega, by simpa only [hj'] using hy'⟩
      · rw [hs]
        change update G x r (word k j') (word k y) (word k ux.2)
        rw [hj', hy']
        exact (hupdate G x r _ _ hw₂).mpr (hl.symm ▸ hz)
  · intro n G x r
    have he := pull_appendRen (Val := Value n) b c x
    have hs := pull_append (Val := Value n) (pull b x) (pull c x)
    change word k (splitTuple W (pull (appendRen W b c) x)).2 =
      F G x r (word k (splitTuple W (pull (appendRen W b c) x)).1) ↔ _
    rw [he, hs]

private theorem Definable.wordAdd (k : ℕ) (a b c : Ren (numberCtx k) Γ) :
    Definable (Δ := Δ) (fun {n} _ x _ => word k (pull (Val := Value n) c x) =
      word k (pull (Val := Value n) a x) + word k (pull (Val := Value n) b x)) := by
  apply Definable.wordFold k b c (fun {n} _ x _ j => word k (pull (Val := Value n) a x) + j)
    (fun _ _ _ _ => by omega)
    (fun {n} _ x _ z => z = word k (pull (Val := Value n) a x))
    (fun _ _ _ _ y z => y+1 = z)
  · intro n G x r z
    simp
  · intro n G x r j z _
    omega
  · intro Θ Ξ ρ σ z
    apply (Definable.wordEq k z (fun i => ρ (a i))).congr
    intro n G x r
    rw [pull_comp a ρ]
  · intro Θ Ξ ρ σ j y z
    exact Definable.wordNext k y z

private theorem Definable.wordMul (k : ℕ) (a b c : Ren (numberCtx k) Γ) :
    Definable (Δ := Δ) (fun {n} _ x _ => word k (pull (Val := Value n) c x) =
      word k (pull (Val := Value n) a x) * word k (pull (Val := Value n) b x)) := by
  apply Definable.wordFold k b c (fun {n} _ x _ j => word k (pull (Val := Value n) a x) * j)
    (fun _ _ _ _ => Nat.mul_le_mul_left _ (Nat.le_succ _))
    (fun _ _ _ z => z = 0)
    (fun {n} _ x _ _ y z => z = y + word k (pull (Val := Value n) a x))
  · intro n G x r z
    simp
  · intro n G x r j z _
    simp only [Nat.mul_succ]
  · intro Θ Ξ ρ σ z
    exact Definable.wordZero k z
  · intro Θ Ξ ρ σ j y z
    apply (Definable.wordAdd k y (fun i => ρ (a i)) z).congr
    intro n G x r
    rw [pull_comp a ρ]

private theorem Definable.wordSum (k : ℕ) (b c : Ren (numberCtx k) Γ)
    (F : ∀ {n : ℕ}, SimpleGraph (Fin n) → Assignment n Γ → RelationAssignment n Δ → ℕ → ℕ)
    (hF : ∀ {Θ : List VariableSort} {Ξ : List (List VariableSort)}
      (ρ : Ren Γ Θ) (σ : Ren Δ Ξ) (j z : Ren (numberCtx k) Θ),
      Definable (fun {n} G x r =>
        word k (pull (Val := Value n) z x) =
          F G (pull (Val := Value n) ρ x) (pull σ r) (word k (pull (Val := Value n) j x)))) :
    Definable (fun {n} G x r => word k (pull (Val := Value n) c x) =
      ∑ i ∈ Finset.range (word k (pull (Val := Value n) b x)), F G x r i) := by
  apply Definable.wordFold k b c (fun G x r j => ∑ i ∈ Finset.range j, F G x r i)
    (fun G x r j => by rw [Finset.sum_range_succ]; omega)
    (fun _ _ _ z => z = 0)
    (fun {n} G x r j y z =>
      ∃ a : Assignment n (numberCtx k), word k a = F G x r j ∧ z = y + word k a)
  · intro n G x r z
    simp
  · intro n G x r j z hzB
    rw [Finset.sum_range_succ]
    constructor
    · rintro ⟨a, ha, hz⟩
      simpa only [ha] using hz
    · intro hz
      have hB : F G x r j < (n+1)^k := by omega
      obtain ⟨a, ha⟩ := word_surj hB
      exact ⟨a, ha, ha.symm ▸ hz⟩
  · intro Θ Ξ ρ σ z
    exact Definable.wordZero k z
  · intro Θ Ξ ρ σ j y z
    let W := numberCtx k
    let wk : ∀ {s}, Position s Θ → Position s (W ++ Θ) := rightPos W
    apply (Definable.existsTuple (A := W)
      ((hF (fun i => wk (ρ i)) σ (fun i => wk (j i)) leftPos).and
        (Definable.wordAdd k (fun i => wk (y i)) leftPos (fun i => wk (z i))))).congr
    intro n G x r
    simp only [wk, pull_comp, pull_rightPos]
    exact exists_congr fun a => by rw [pull_leftPos a x]

private def oneRen (a : Position .number Γ) : Ren (numberCtx 1) Γ
  | _, .here => a
  | _, .there i => nomatch i

private theorem word_one_val {n : ℕ} (a : Assignment n (numberCtx 1)) :
    word 1 a = a.1.val := by
  rw [word_succ_val]
  have h : word 0 a.2 < 1 := (wordEquiv n 0 _).isLt
  simp only [pow_zero, one_mul]
  omega

private theorem Definable.digitEq (k : ℕ) (a : Ren (numberCtx (k+1)) Γ)
    (b : Position .number Γ) :
    Definable (Δ := Δ) (fun {n} _ x _ => word (k+1) (pull (Val := Value n) a x) =
      (Tuple.get (Value := Value n) (a := .number) b x).val) := by
  induction k with
  | zero =>
    apply (Definable.eq (a Position.here) b).congr
    intro n G x r
    rw [word_one_val]
    exact Fin.val_inj.symm
  | succ k ih =>
    let head : Position .number Γ := a Position.here
    let tail : Ren (numberCtx (k+1)) Γ := fun i => a (.there i)
    apply ((Definable.wordZero 1 (oneRen head)).and (ih tail)).congr
    intro n G x r
    rw [word_one_val, word_succ_val]
    let h := (Tuple.get (Value := Value n) (a := .number) head x).val
    let t := word (k+1) (pull (Val := Value n) tail x)
    let d := (Tuple.get (Value := Value n) (a := .number) b x).val
    let m := (n+1)^(k+1)
    change (h = 0 ∧ t = d) ↔ t + m*h = d
    constructor
    · rintro ⟨hh, ht⟩
      simp [hh, ht]
    · intro he
      have hd : d < n+1 := (Tuple.get (Value := Value n) (a := .number) b x).isLt
      have hm : n+1 ≤ m := by
        have := Nat.pow_le_pow_right (n := n+1) (by omega) (show 1 ≤ k+1 by omega)
        simpa [m, pow_one] using this
      have hh : h = 0 := by
        by_contra! hne
        have hge := Nat.mul_le_mul_left m (show 1 ≤ h by omega)
        rw [Nat.mul_one] at hge
        omega
      simp_all

private theorem Definable.wordCount (k : ℕ) (a : Ren (numberCtx (k+1)) Γ)
    {p : ModelPred (.vertex :: Γ) Δ} (hp : Definable p) :
    Definable (fun {n} G x r => word (k+1) (pull (Val := Value n) a x) =
      Nat.card {v : Fin n // p G (v, x) r}) := by
  have hp' := hp.subst (lift (s := VariableSort.vertex) (fun i => Position.there (b := VariableSort.number) i)) (fun i => i)
  apply (Definable.existsTuple (A := [.number])
    ((hp'.countEq Position.here).and
      (Definable.digitEq k (fun i => Position.there (a i)) Position.here))).congr
  intro n G x r
  let K := Nat.card {v : Fin n // p G (v, x) r}
  have hw (z : Value n .number) :
      pull (fun i => Position.there (a i)) (show Assignment n (.number :: Γ) from (z,x)) = pull a x :=
    pull_through_right (Val := Value n) a (B := [.number]) (z,()) x
  have hpull (z : Value n .number) (v : Fin n) :
      pull (Val := Value n) (lift (s := VariableSort.vertex) (fun i => Position.there (b := VariableSort.number) i))
        (show Assignment n (.vertex :: .number :: Γ) from (v,z,x)) = (v, x) := by
    change (v, pull (fun i => Position.there i) (show Assignment n (.number :: Γ) from (z,x))) = _
    exact Prod.ext rfl (pull_rightPos (Val := Value n) [.number] (z,()) x)
  have hr : pull (Val := fun A => Set (Assignment n A)) (fun i => i) r = r := by
    exact tuple_ext (fun i => get_pull (fun i => i) r i)
  have hex : (∃ z : Fin (n+1), K = z.val ∧ word (k+1) (pull (Val := Value n) a x) = z.val)
       ↔ word (k+1) (pull (Val := Value n) a x) = K := by
    constructor
    · rintro ⟨z, hK, hz⟩
      exact hz.trans hK.symm
    · intro he
      have hB : K ≤ n := by
        dsimp [K]
        simpa using Nat.card_le_card_of_injective Subtype.val
          (Subtype.val_injective (p := fun v : Fin n => p G (v,x) r))
      exact ⟨⟨K, by omega⟩, rfl, he⟩
  have hk (z : Value n .number) : Nat.card {v : Fin n //
      p G (pull (Val := Value n) (lift (s := VariableSort.vertex)
        (fun i => Position.there (b := VariableSort.number) i))
          (show Assignment n (.vertex :: .number :: Γ) from (v,z,x)))
        (pull (Val := fun A => Set (Assignment n A)) (fun i => i) r)} = K :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun v => by rw [hpull z v, hr]; rfl))
  apply Iff.trans _ hex
  constructor
  · rintro ⟨⟨z,_⟩, hz⟩
    exact ⟨z, (hk z).symm.trans hz.1, (congrArg (word (k+1)) (hw z)).symm.trans hz.2⟩
  · rintro ⟨z,hK,hz⟩
    exact ⟨(z,()), (hk z).trans hK, (congrArg (word (k+1)) (hw z)).trans hz⟩

private theorem Definable.evenSize :
    Definable (Γ := Γ) (Δ := Δ) (fun {n} _ _ _ => Even n) := by
  let a : Ren (numberCtx 1) (.number :: .number :: Γ) := oneRen .here
  let b : Ren (numberCtx 1) (.number :: .number :: Γ) := oneRen (.there .here)
  let c := Definable.wordCount 0 b (Definable.false (Δ := Δ)).not
  apply (Definable.existsTuple (A := [.number, .number])
    (c.and (Definable.wordAdd 1 a a b))).congr
  intro n G x r
  have hb (u v : Fin (n+1)) :
      word 1 (pull (Val := Value n) b (show Assignment n (.number :: .number :: Γ) from (u,v,x))) = v.val := by
    rw [word_one_val]
    rfl
  have ha (u v : Fin (n+1)) :
      word 1 (pull (Val := Value n) a (show Assignment n (.number :: .number :: Γ) from (u,v,x))) = u.val := by
    rw [word_one_val]
    rfl
  have hc : Nat.card {v : Fin n // ¬False} = n := by
    exact (Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => not_false))).trans (by simp)
  change (∃ (uv : Assignment n [.number, .number]),
    word 1 (pull (Val := Value n) b (show Assignment n (.number :: .number :: Γ) from (uv.1,uv.2.1,x))) =
      Nat.card {v : Fin n // ¬False} ∧
    word 1 (pull (Val := Value n) b (show Assignment n (.number :: .number :: Γ) from (uv.1,uv.2.1,x))) =
      word 1 (pull (Val := Value n) a (show Assignment n (.number :: .number :: Γ) from (uv.1,uv.2.1,x))) +
      word 1 (pull (Val := Value n) a (show Assignment n (.number :: .number :: Γ) from (uv.1,uv.2.1,x)))) ↔ _
  constructor
  · rintro ⟨⟨u,v,_⟩, hn, h⟩
    exact ⟨u.val, hc.symm.trans ((hb u v).symm.trans hn).symm |>.trans
      ((hb u v).symm.trans h |>.trans (congrArg₂ Nat.add (ha u v) (ha u v)))⟩
  · rintro ⟨u, hu⟩
    have h : u < n+1 := by omega
    let a' : Fin (n+1) := ⟨u,h⟩
    let b' : Fin (n+1) := ⟨n,by omega⟩
    refine ⟨(a',b',()), ?_, ?_⟩
    · exact (hb a' b').trans hc.symm
    · exact (hb a' b').trans (hu.trans (congrArg₂ Nat.add (ha a' b').symm (ha a' b').symm))

private theorem Definable.emptyGraph :
    Definable (Γ := Γ) (Δ := Δ) (fun {n} _ _ _ => n = 0) := by
  apply (Definable.existsTuple (A := [.vertex]) Definable.false.not).not.congr
  intro n G x r
  constructor
  · intro hn
    by_contra he
    exact hn ⟨((⟨0, by omega⟩ : Fin n), ()), not_false⟩
  · intro hn h
    obtain ⟨⟨v,_⟩,_⟩ := h
    exact Nat.not_lt_zero v.val (hn ▸ v.isLt)

private theorem Definable.wordMax (k : ℕ) (a : Ren (numberCtx k) Γ) :
    Definable (Δ := Δ) (fun {n} _ x _ => word k (pull (Val := Value n) a x) = (n+1)^k - 1) := by
  let W := numberCtx k
  let wk : Ren W (W ++ Γ) := fun i => rightPos W (a i)
  apply (Definable.existsTuple (A := W) (Definable.wordLT k wk leftPos)).not.congr
  intro n G x r
  let j := word k (pull (Val := Value n) a x)
  have hj : j < (n+1)^k := (wordEquiv n k _).isLt
  have hw (z : Assignment n W) :
      word k (pull (Val := Value n) wk (Tuple.append W z x)) = j :=
    congrArg (word k) (pull_through_right a z x)
  have hz (z : Assignment n W) :
      word k (pull (Val := Value n) leftPos (Tuple.append W z x)) = word k z :=
    congrArg (word k) (pull_leftPos z x)
  constructor
  · intro hn
    by_contra hne
    have hh : j+1 < (n+1)^k := by
      change j ≠ (n+1)^k - 1 at hne
      omega
    obtain ⟨z, he⟩ := word_surj hh
    exact hn ⟨z, by rw [hw z, hz z, he]; omega⟩
  · rintro h ⟨z,hlt⟩
    rw [hw z, hz z] at hlt
    change j = (n+1)^k - 1 at h
    have hz' : word k z < (n+1)^k := (wordEquiv n k _).isLt
    omega

private theorem sum_threshold_counts {α : Type} [Fintype α] (f : α → ℕ) (m : ℕ)
    (hf : ∀ i, f i ≤ m) :
    ∑ j ∈ Finset.range m, Nat.card {i // j < f i} = ∑ i, f i := by
  have card_eq_sum (j : ℕ) :
      Nat.card {i // j < f i} = ∑ i, if j < f i then 1 else 0 := by
    rw [Nat.card_eq_fintype_card, ← Finset.sum_filter, Finset.sum_const]
    simp only [nsmul_eq_mul, mul_one]
    exact Fintype.card_of_subtype _ (fun i => by simp)
  simp only [card_eq_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_filter]
  have he : (Finset.range m).filter (· < f i) = Finset.range (f i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun h => ⟨h.trans_le (hf i), h⟩⟩
  simp [he]

private abbrev vertexAt {n : ℕ} (a : Position .vertex Γ) (x : Assignment n Γ) : Fin n :=
  Tuple.get (Value := Value n) (a := .vertex) a x

private theorem Definable.vertexSum (k : ℕ) (out : Ren (numberCtx (k+1)) Γ)
    (f : ∀ {n : ℕ}, SimpleGraph (Fin n) → Assignment n Γ → RelationAssignment n Δ → Fin n → ℕ)
    (hf : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) x r v, f G x r v < (n+1)^(k+1))
    (hdef : ∀ {Θ : List VariableSort} {Ξ : List (List VariableSort)}
      (ρ : Ren Γ Θ) (σ : Ren Δ Ξ) (v : Position .vertex Θ) (z : Ren (numberCtx (k+1)) Θ),
      Definable (fun {n} G x r => word (k+1) (pull (Val := Value n) z x) =
        f G (pull (Val := Value n) ρ x) (pull σ r) (vertexAt v x))) :
    Definable (fun {n} G x r => word (k+1) (pull (Val := Value n) out x) =
      ∑ v, f G x r v) := by
  let W := numberCtx (k+1)
  let count (n : ℕ) (G : SimpleGraph (Fin n)) (x : Assignment n Γ)
      (r : RelationAssignment n Δ) (j : ℕ) := Nat.card {v : Fin n // j < f G x r v}
  have hc {Θ : List VariableSort} {Ξ : List (List VariableSort)}
      (ρ : Ren Γ Θ) (σ : Ren Δ Ξ) (j z : Ren W Θ) :
      Definable (fun {n} G x r =>
        word (k+1) (pull (Val := Value n) z x) =
        count n G (pull (Val := Value n) ρ x) (pull σ r) (word (k+1) (pull (Val := Value n) j x))) := by
    let wk : Ren Θ (.vertex :: Θ) := fun p => Position.there p
    have hcomp : Definable (Γ := .vertex :: Θ) (Δ := Ξ) (fun {n} G x r =>
        word (k+1) (pull (Val := Value n) (fun i => wk (j i)) x) <
        f G (pull (Val := Value n) (fun i => wk (ρ i)) x) (pull σ r) (vertexAt .here x)) := by
      apply (Definable.existsTuple (A := W)
        ((hdef (fun i => rightPos W (wk (ρ i))) σ (rightPos W .here) leftPos).and
          (Definable.wordLT (k+1) (fun i => rightPos W (wk (j i))) leftPos))).congr
      intro n G x r
      let F := f G (pull (Val := Value n) (fun i => wk (ρ i)) x) (pull σ r) (vertexAt .here x)
      let J := word (k+1) (pull (Val := Value n) (fun i => wk (j i)) x)
      have hi (a : Assignment n W) :
          word (k+1) (pull (Val := Value n) leftPos (Tuple.append W a x)) = word (k+1) a :=
        congrArg (word (k+1)) (pull_leftPos a x)
      have hF (a : Assignment n W) :
          f G (pull (Val := Value n) (fun i => rightPos W (wk (ρ i))) (Tuple.append W a x))
            (pull σ r) (vertexAt (rightPos W .here) (Tuple.append W a x)) = F := by
        dsimp only [F]
        rw [pull_through_right (fun i => wk (ρ i)) a x]
        exact congrArg (f G _ _) (get_rightPos W a x Position.here)
      have hJ (a : Assignment n W) :
          word (k+1) (pull (Val := Value n) (fun i => rightPos W (wk (j i)))
            (Tuple.append W a x)) = J :=
        congrArg (word (k+1)) (pull_through_right (fun i => wk (j i)) a x)
      constructor
      · rintro ⟨a, ha, hb⟩
        change J < F
        exact ((hJ a).symm.trans_lt hb).trans_le ((ha.trans (hF a)).le)
      · intro h
        have hB : F < (n+1)^(k+1) := hf G _ _ _
        obtain ⟨a, ha⟩ := word_surj hB
        refine ⟨a, (hi a).trans (ha.trans (hF a).symm), ?_⟩
        rw [hi a, hJ a, ha]
        exact h
    apply (Definable.wordCount k z hcomp).congr
    intro n G x r
    have hρ (v : Fin n) : pull (Val := Value n) (fun i => wk (ρ i))
        (show Assignment n (.vertex :: Θ) from (v,x)) = pull ρ x :=
      pull_through_right (Val := Value n) ρ (B := [.vertex]) (v,()) x
    have hj (v : Fin n) : pull (Val := Value n) (fun i => wk (j i))
        (show Assignment n (.vertex :: Θ) from (v,x)) = pull j x :=
      pull_through_right (Val := Value n) j (B := [.vertex]) (v,()) x
    unfold count
    exact (congrArg (fun m => word (k+1) (pull (Val := Value n) z x) = m)
      (Nat.card_congr (Equiv.subtypeEquivRight (fun v => by rw [hρ v, hj v]; rfl)))).to_iff
  apply (Definable.existsTuple (A := W)
    ((Definable.wordMax (k+1) leftPos).and (Definable.wordSum (k+1) leftPos
      (fun i => rightPos W (out i)) (fun G x r j => count _ G (pull (rightPos W) x) r j)
      (fun ρ σ j z => (hc (fun i => ρ (rightPos W i)) σ j z).congr (by
        intro n G x r
        rw [pull_comp (Val := Value n) (rightPos W) ρ]))))).congr
  intro n G x r
  let m := (n+1)^(k+1)-1
  have hl (a : Assignment n W) :
      word (k+1) (pull (Val := Value n) leftPos (Tuple.append W a x)) = word (k+1) a :=
    congrArg (word (k+1)) (pull_leftPos a x)
  have ho (a : Assignment n W) :
      word (k+1) (pull (Val := Value n) (fun i => rightPos W (out i)) (Tuple.append W a x)) =
        word (k+1) (pull (Val := Value n) out x) :=
    congrArg (word (k+1)) (pull_through_right out a x)
  have hp (a : Assignment n W) :
      pull (Val := Value n) (rightPos W) (Tuple.append W a x) = x := pull_rightPos W a x
  have hs : ∑ j ∈ Finset.range m, count n G x r j = ∑ v, f G x r v :=
    sum_threshold_counts _ _ (fun v => by have := hf G x r v; dsimp [m]; omega)
  constructor
  · rintro ⟨a, hmax, hsum⟩
    simp only [hp a, ho a, hmax] at hsum
    exact hsum.trans hs
  · intro he
    have hm : m < (n+1)^(k+1) := by
      have : 0 < (n+1)^(k+1) := by positivity
      dsimp [m]
      omega
    obtain ⟨a, ha⟩ := word_surj hm
    have hmax := (hl a).trans ha
    refine ⟨a,hmax,?_⟩
    simp only [hp a, ho a, hmax]
    exact he.trans hs.symm


private theorem Definable.wordSub (k : ℕ) (a b c : Ren (numberCtx k) Γ) :
    Definable (Δ := Δ) (fun {n} _ x _ => word k (pull (Val := Value n) c x) =
      word k (pull (Val := Value n) a x) - word k (pull (Val := Value n) b x)) :=
  ((Definable.wordLE k a b).and (Definable.wordZero k c)).or (Definable.wordAdd k b c a)
    |>.congr (by intro n G x r; omega)

private theorem Definable.wordMin (k : ℕ) (a b c : Ren (numberCtx k) Γ) :
    Definable (Δ := Δ) (fun {n} _ x _ => word k (pull (Val := Value n) c x) =
      min (word k (pull (Val := Value n) a x)) (word k (pull (Val := Value n) b x))) :=
  ((Definable.wordLE k a b).and (Definable.wordEq k c a)).or
      ((Definable.wordLE k b a).and (Definable.wordEq k c b))
    |>.congr (by intro n G x r; omega)

open scoped Classical

private abbrev W (k : ℕ) := numberCtx (k + 1)

private abbrev ModelNum (Γ : List VariableSort) (Δ : List (List VariableSort)) :=
  ∀ {n : ℕ}, SimpleGraph (Fin n) → Assignment n Γ → RelationAssignment n Δ → ℕ

private abbrev wordAt {n k : ℕ} (a : Ren (W k) Γ) (x : Assignment n Γ) : ℕ :=
  word (k+1) (pull (Val := Value n) a x)

private def cap (k n : ℕ) := (n+1)^(k+1)

private theorem word_lt_cap {n k : ℕ} (a : Assignment n (W k)) :
    word (k+1) a < cap k n := (wordEquiv n (k+1) a).isLt

private def sat (k n a : ℕ) := min a (cap k n - 1)

private theorem sat_lt (k n a : ℕ) : sat k n a < cap k n := by
  have hp : 0 < cap k n := by unfold cap; positivity
  exact (min_le_right ..).trans_lt (by omega)

private theorem sat_eq {k n a : ℕ} (h : a < cap k n) : sat k n a = a :=
  min_eq_left (by omega)

private theorem pull_id {α : Type} {Val : α → Type} {A : List α} (x : Tuple Val A) :
    pull (fun i => i) x = x :=
  tuple_ext (fun i => get_pull (fun i => i) x i)

/-- A numerical function with a bound and a formula for the graph of its value
in base `n+1`. -/
private def Num (k : ℕ) (f : ModelNum Γ Δ) : Prop :=
  (∀ {n : ℕ} (G : SimpleGraph (Fin n)) x r, f G x r < cap k n) ∧
  Definable (Γ := W k ++ Γ) (Δ := Δ) (fun {n} G x r =>
    wordAt (k := k) leftPos x = f G (pull (Val := Value n) (rightPos (W k)) x) r)

namespace Num

variable {k : ℕ} {f g : ModelNum Γ Δ}

private theorem congr (hf : Num k f) (h : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) x r, f G x r = g G x r) :
    Num k g := by
  refine ⟨?_, hf.2.congr ?_⟩
  · intro n G x r
    change g G x r < cap k n
    rw [← h G x r]
    exact hf.1 G x r
  · intro n G x r
    exact (congrArg (wordAt (k := k) leftPos x = ·) (h G _ r)).to_iff

private theorem atWord (hf : Num k f) {Θ Ξ} (ρ : Ren Γ Θ) (σ : Ren Δ Ξ) (z : Ren (W k) Θ) :
    Definable (fun {n} G x r => wordAt (k := k) z x =
      f G (pull (Val := Value n) ρ x) (pull σ r)) := by
  apply (hf.2.subst (appendRen (W k) z ρ) σ).congr
  intro n G x r
  rw [pull_appendRen (Val := Value n), pull_rightPos]
  change (word (k+1) (pull leftPos _) = _) ↔ _
  rw [pull_leftPos]

private theorem subst (hf : Num k f) {Θ Ξ} (ρ : Ren Γ Θ) (σ : Ren Δ Ξ) :
    Num k (fun {n} G x r => f G (pull (Val := Value n) ρ x) (pull σ r)) := by
  refine ⟨fun G _ _ => hf.1 G _ _, ?_⟩
  apply (hf.atWord (fun i => rightPos (W k) (ρ i)) σ leftPos).congr
  intro n G x r
  rw [pull_comp (Val := Value n) ρ (rightPos (W k))]

private theorem var (k : ℕ) (a : Ren (W k) Γ) :
    Num (Δ := Δ) k (fun {n} _ x _ => wordAt (k := k) a x) :=
  ⟨fun _ _ _ => word_lt_cap _, (Definable.wordEq (k+1) leftPos
    (fun i => rightPos (W k) (a i))).congr (by
      intro n G x r
      rw [pull_comp (Val := Value n) a (rightPos (W k))])⟩

private theorem clamp (f : ModelNum Γ Δ)
    (hf : Definable (Γ := W k ++ Γ) (Δ := Δ) (fun {n} G x r =>
      wordAt (k := k) leftPos x = f G (pull (Val := Value n) (rightPos (W k)) x) r)) :
    Num k (fun {n} G x r => sat k n (f G x r)) := by
  let absent := (Definable.existsTuple hf).not.subst (rightPos (W k)) (fun i => i)
  refine ⟨fun G x r => sat_lt k _ _, (hf.or (absent.and (Definable.wordMax (k+1) leftPos))).congr ?_⟩
  intro n G x r
  have h (a : Assignment n (W k)) :
      wordAt (k := k) leftPos (Tuple.append (W k) a (pull (Val := Value n) (rightPos (W k)) x)) =
        word (k+1) a := congrArg (word (k+1)) (pull_leftPos _ _)
  simp only [pull_rightPos, pull_id, h]
  let b := f G (pull (Val := Value n) (rightPos (W k)) x) r
  have he : (∃ a : Assignment n (W k), word (k+1) a = b) ↔ b < cap k n :=
    ⟨fun ⟨a, ha⟩ => ha ▸ word_lt_cap a, word_surj⟩
  change (_ = b ∨ (¬ ∃ a : Assignment n (W k), word (k+1) a = b) ∧ _ = cap k n - 1) ↔
    _ = sat k n b
  rw [he]
  have hw := word_lt_cap (k := k) (pull (Val := Value n) leftPos x)
  by_cases hb : b < cap k n
  · simp [hb, sat_eq hb]
  · have hs : sat k n b = cap k n - 1 := min_eq_right (by omega)
    simp only [hb, not_false_eq_true, true_and, hs]
    exact or_iff_right (fun he => hb (he ▸ hw))

end Num

namespace Definable

private theorem existsV {p : ModelPred (.vertex :: Γ) Δ} (hp : Definable p) :
    Definable (fun {n} G x r => ∃ v : Fin n, p G (v,x) r) :=
  (existsTuple (A := [.vertex]) hp).congr (by
    intro n G x r
    constructor
    · rintro ⟨⟨v,_⟩, hv⟩
      exact ⟨v,hv⟩
    · rintro ⟨v,hv⟩
      exact ⟨(v,()),hv⟩)

private theorem forallV {p : ModelPred (.vertex :: Γ) Δ} (hp : Definable p) :
    Definable (fun {n} G x r => ∀ v : Fin n, p G (v,x) r) :=
  hp.not.existsV.not.congr (by intro n G x r; simp)

private theorem onWords {k : ℕ} {f g : ModelNum Γ Δ} (hf : Num k f) (hg : Num k g)
    (Q : ∀ {n : ℕ}, Assignment n Γ → ℕ → ℕ → Prop)
    (hQ : ∀ {Θ : List VariableSort} (ρ : Ren Γ Θ) (a b : Ren (W k) Θ),
      Definable (Δ := Δ) (fun {n} _ x _ => Q (pull (Val := Value n) ρ x)
        (wordAt (k := k) a x) (wordAt (k := k) b x))) :
    Definable (fun {n} G x r => Q x (f G x r) (g G x r)) := by
  let A := W k ++ W k
  let a : Ren (W k) (A ++ Γ) := fun i => leftPos (leftPos i)
  let b : Ren (W k) (A ++ Γ) := fun i => leftPos (rightPos (W k) i)
  let wk : Ren Γ (A ++ Γ) := rightPos A
  apply (existsTuple (A := A) (((hf.atWord wk (fun i => i) a).and
    (hg.atWord wk (fun i => i) b)).and (hQ wk a b))).congr
  intro n G x r
  have ha (u : Assignment n A) :
      wordAt (k := k) a (Tuple.append A u x) = word (k+1) (pull leftPos u) :=
    congrArg (word (k+1)) (pull_through_left leftPos u x)
  have hb (u : Assignment n A) :
      wordAt (k := k) b (Tuple.append A u x) = word (k+1) (pull (rightPos (W k)) u) :=
    congrArg (word (k+1)) (pull_through_left (rightPos (W k)) u x)
  simp only [wk, pull_rightPos, pull_id, ha, hb]
  constructor
  · rintro ⟨u, ⟨hu, hv⟩, h⟩
    rwa [hu, hv] at h
  · intro h
    obtain ⟨u, hu⟩ := word_surj (hf.1 G x r)
    obtain ⟨v, hv⟩ := word_surj (hg.1 G x r)
    exact ⟨Tuple.append (W k) u v, by simp only [pull_leftPos, pull_rightPos, hu, hv, h, and_self]⟩

private theorem numLt {k : ℕ} {f g : ModelNum Γ Δ} (hf : Num k f) (hg : Num k g) :
    Definable (fun {n} G x r => f G x r < g G x r) :=
  onWords hf hg (fun _ a b => a < b) (fun _ => Definable.wordLT (k+1))

private theorem numLe {k : ℕ} {f g : ModelNum Γ Δ} (hf : Num k f) (hg : Num k g) :
    Definable (fun {n} G x r => f G x r ≤ g G x r) :=
  onWords hf hg (fun _ a b => a ≤ b) (fun _ => Definable.wordLE (k+1))

private theorem numEq {k : ℕ} {f g : ModelNum Γ Δ} (hf : Num k f) (hg : Num k g) :
    Definable (fun {n} G x r => f G x r = g G x r) :=
  onWords hf hg (fun _ a b => a = b) (fun _ => Definable.wordEq (k+1))

end Definable

namespace Num

variable {k : ℕ} {f g : ModelNum Γ Δ}

private theorem bin (hf : Num k f) (hg : Num k g) (op : ℕ → ℕ → ℕ)
    (h : ∀ {Θ : List VariableSort} (z a b : Ren (W k) Θ),
      Definable (Δ := Δ) (fun {n} _ x _ => wordAt (k := k) z x =
        op (wordAt (k := k) a x) (wordAt (k := k) b x))) :
    Num k (fun {n} G x r => sat k n (op (f G x r) (g G x r))) := by
  apply Num.clamp
  apply (Definable.onWords (hf.subst (rightPos (W k)) (fun i => i))
    (hg.subst (rightPos (W k)) (fun i => i))
    (fun x a b => wordAt (k := k) leftPos x = op a b)
    (fun ρ a b => (h (fun i => ρ (leftPos i)) a b).congr (by
      intro n G x r
      simp only [wordAt, pull_comp (Val := Value n) leftPos ρ]))).congr
  intro n G x r
  simp only [pull_id]

private theorem add (hf : Num k f) (hg : Num k g) :
    Num k (fun {n} G x r => sat k n (f G x r + g G x r)) :=
  hf.bin hg Nat.add (fun z a b => Definable.wordAdd (k+1) a b z)

private theorem sub (hf : Num k f) (hg : Num k g) :
    Num k (fun {n} G x r => f G x r - g G x r) :=
  (hf.bin hg Nat.sub (fun z a b => Definable.wordSub (k+1) a b z)).congr
    (fun G x r => sat_eq ((Nat.sub_le ..).trans_lt (hf.1 G x r)))

private theorem mul (hf : Num k f) (hg : Num k g) :
    Num k (fun {n} G x r => sat k n (f G x r * g G x r)) :=
  hf.bin hg Nat.mul (fun z a b => Definable.wordMul (k+1) a b z)

private theorem min (hf : Num k f) (hg : Num k g) :
    Num k (fun {n} G x r => min (f G x r) (g G x r)) :=
  (hf.bin hg Min.min (fun z a b => Definable.wordMin (k+1) a b z)).congr
    (fun G x r => sat_eq ((min_le_left ..).trans_lt (hf.1 G x r)))

private theorem ite {p : ModelPred Γ Δ} (hp : Definable p) (hf : Num k f) (hg : Num k g) :
    Num k (fun {n} G x r => if p G x r then f G x r else g G x r) := by
  refine ⟨fun G x r => ?_, ?_⟩
  · change (if p G x r then f G x r else g G x r) < _
    split <;> first | apply hf.1 | apply hg.1
  let ρ : Ren Γ (W k ++ Γ) := rightPos (W k)
  let h := hp.subst ρ (fun i => i)
  apply ((h.and (hf.atWord ρ (fun i => i) leftPos)).or
    (h.not.and (hg.atWord ρ (fun i => i) leftPos))).congr
  intro n G x r
  rw [pull_id]
  by_cases he : p G (pull (Val := Value n) ρ x) r <;> simp [he, ρ] at *

private theorem zero (k : ℕ) : Num (Γ := Γ) (Δ := Δ) k (fun _ _ _ => 0) :=
  ⟨fun _ _ _ => by unfold cap; positivity, Definable.wordZero (k+1) leftPos⟩

private theorem one (k : ℕ) :
    Num (Γ := Γ) (Δ := Δ) k (fun {n} _ _ _ => sat k n 1) := by
  apply Num.clamp
  let wk : Ren (W k) (W k ++ (W k ++ Γ)) := fun i => rightPos (W k) (leftPos i)
  apply (Definable.existsTuple (A := W k) ((Definable.wordZero (k+1) leftPos).and
    (Definable.wordNext (k+1) leftPos wk))).congr
  intro n G x r
  have hw (a : Assignment n (W k)) :
      wordAt (k := k) wk (Tuple.append (W k) a x) = wordAt (k := k) leftPos x :=
    congrArg (word (k+1)) (pull_through_right leftPos a x)
  simp only [wordAt, pull_leftPos, hw]
  change (∃ a : Assignment n (W k), word (k+1) a = 0 ∧
    word (k+1) a + 1 = word (k+1) (pull leftPos x)) ↔ _
  constructor
  · rintro ⟨a, ha, hz⟩
    simpa [ha] using hz.symm
  · intro hz
    obtain ⟨a,ha⟩ := word_surj (n := n) (k := k+1) (by positivity : 0 < (n+1)^(k+1))
    exact ⟨a,ha,by simpa [ha] using hz.symm⟩

private theorem count (k : ℕ) {p : ModelPred (.vertex :: Γ) Δ} (hp : Definable p) :
    Num k (fun {n} G x r => Nat.card {v : Fin n // p G (v,x) r}) := by
  refine ⟨fun {n} G x r => ?_, ?_⟩
  · have h := Nat.card_le_card_of_injective Subtype.val
      (Subtype.val_injective (p := fun v : Fin n => p G (v,x) r))
    simp only [Nat.card_fin] at h
    exact (h.trans_lt (Nat.lt_succ_self n)).trans_le
      (Nat.le_self_pow (by omega) _)
  · let ρ : Ren (.vertex :: Γ) (.vertex :: (W k ++ Γ)) := lift (rightPos (W k))
    apply (Definable.wordCount k leftPos (hp.subst ρ (fun i => i))).congr
    intro n G x r
    simp only [pull_id]
    have h (v : Fin n) : pull (Val := Value n) ρ
        (show Assignment n (.vertex :: (W k ++ Γ)) from (v,x)) =
          (show Assignment n (.vertex :: Γ) from (v,pull (rightPos (W k)) x)) :=
      pull_lift (Val := Value n) (s := .vertex) (rightPos (W k)) v x
    exact (congrArg (wordAt (k := k) leftPos x = ·)
      (Nat.card_congr (Equiv.subtypeEquivRight (fun v => by rw [h v])))).to_iff

private theorem size (k : ℕ) : Num (Γ := Γ) (Δ := Δ) k (fun {n} _ _ _ => n) :=
  (count k (Definable.false (Γ := .vertex :: Γ) (Δ := Δ)).not).congr (fun {_} _ _ _ => by
    simpa using Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => not_false)))

private theorem sum (k : ℕ) {f : ModelNum (.vertex :: Γ) Δ} (hf : Num k f) :
    Num k (fun {n} G x r => sat k n (∑ v : Fin n, f G (v,x) r)) := by
  apply Num.clamp
  apply Definable.vertexSum k leftPos
    (fun G x r v => f G (v, pull (rightPos (W k)) x) r) (fun G x r v => hf.1 G _ r)
  intro Θ Ξ ρ σ v z
  let ρ' : Ren Γ Θ := fun i => ρ (rightPos (W k) i)
  let η : Ren (.vertex :: Γ) Θ
    | _, .here => v
    | _, .there i => ρ' i
  apply (hf.atWord η σ z).congr
  intro n G x r
  rw [← pull_comp (Val := Value n) (rightPos (W k)) ρ]
  rfl

end Num

private def pick (P : ℕ → Prop) : ℕ := if h : ∃ a, P a then Nat.find h else 0

private theorem pick_spec (P : ℕ → Prop) (a : ℕ) :
    a = pick P ↔ (P a ∧ ∀ b, P b → a ≤ b) ∨ (¬ ∃ b, P b) ∧ a = 0 := by
  by_cases h : ∃ b, P b
  · rw [pick, dif_pos h]
    simp only [h, not_true_eq_false, false_and, or_false]
    exact ⟨fun he => he ▸ ⟨Nat.find_spec h, fun _ => Nat.find_min' h⟩,
      fun ⟨ha, hm⟩ => le_antisymm (hm _ (Nat.find_spec h)) (Nat.find_min' h ha)⟩
  · simp [pick, h, show ¬ P a from fun ha => h ⟨a,ha⟩]

private theorem pick_unique {P : ℕ → Prop} {a : ℕ} (ha : P a) (hu : ∀ b, P b → b = a) :
    pick P = a :=
  ((pick_spec P a).mpr (Or.inl ⟨ha, fun b hb => (hu b hb).ge⟩)).symm

private theorem Num.choose (k : ℕ) {p : ModelPred (W k ++ Γ) Δ} (hp : Definable p) :
    Num k (fun {n} G x r => pick (fun j =>
      ∃ a : Assignment n (W k), word (k+1) a = j ∧ p G (Tuple.append (W k) a x) r)) := by
  refine ⟨fun {n} G x r => ?_, ?_⟩
  · let P := fun j => ∃ a : Assignment n (W k),
      word (k+1) a = j ∧ p G (Tuple.append (W k) a x) r
    change pick P < cap k n
    rcases (pick_spec P (pick P)).mp rfl with ⟨⟨a,ha,_⟩,_⟩ | ⟨_,h⟩
    · exact ha ▸ word_lt_cap a
    · rw [h]; unfold cap; positivity
  let wk : Ren (W k) (W k ++ (W k ++ Γ)) := fun i => rightPos (W k) (leftPos i)
  let σ : Ren (W k ++ Γ) (W k ++ (W k ++ Γ)) := extend (W k) (rightPos (W k))
  let least := (Definable.existsTuple (A := W k) ((hp.subst σ (fun i => i)).and
    (Definable.wordLT (k+1) leftPos wk))).not
  let none := (Definable.existsTuple hp).not.subst (rightPos (W k)) (fun i => i)
  apply ((hp.and least).or (none.and (Definable.wordZero (k+1) leftPos))).congr
  intro n G x r
  let X := pull (Val := Value n) (rightPos (W k)) x
  let z := pull (Val := Value n) leftPos x
  let P := fun j => ∃ a : Assignment n (W k),
    word (k+1) a = j ∧ p G (Tuple.append (W k) a X) r
  have hw (a : Assignment n (W k)) : word (k+1) (pull (Val := Value n) wk
      (Tuple.append (W k) a x)) = word (k+1) z :=
    congrArg (word (k+1)) (pull_through_right leftPos a x)
  simp only [σ, pull_extend, pull_leftPos, pull_rightPos, pull_id, hw, wordAt]
  rw [← append_split (W k) x]
  simp only [splitTuple, pull_leftPos, pull_rightPos]
  change (p G (Tuple.append (W k) z X) r ∧
      (¬ ∃ a : Assignment n (W k), p G (Tuple.append (W k) a X) r ∧
        word (k+1) a < word (k+1) z)) ∨
      (¬ ∃ a : Assignment n (W k), p G (Tuple.append (W k) a X) r) ∧
        word (k+1) z = 0 ↔ word (k+1) z = pick P
  rw [pick_spec]
  have hwit (a b : Assignment n (W k)) (h : word (k+1) a = word (k+1) b) : a = b :=
    (wordEquiv n (k+1)).injective (Fin.val_inj.mp h)
  constructor
  · rintro (⟨hpz,hl⟩ | ⟨hn,hz⟩)
    · apply Or.inl
      refine ⟨⟨z,rfl,hpz⟩, ?_⟩
      rintro j ⟨a,ha,hpa⟩
      exact le_of_not_gt (fun h => hl ⟨a,hpa,ha.symm ▸ h⟩)
    · apply Or.inr
      refine ⟨?_, hz⟩
      intro hex
      obtain ⟨j,hj⟩ := hex
      obtain ⟨a,_,ha⟩ := hj
      exact hn ⟨a,ha⟩
  · rintro (⟨⟨a,ha,hpa⟩,hl⟩ | ⟨hn,hz⟩)
    · apply Or.inl
      have hae : a = z := hwit _ _ ha
      refine ⟨?_, ?_⟩
      · simpa only [hae] using hpa
      · rintro ⟨b,hb,hlt⟩
        exact (not_lt_of_ge (hl _ ⟨b,rfl,hb⟩)) hlt
    · exact Or.inr ⟨fun ⟨a,ha⟩ => hn ⟨_,a,rfl,ha⟩,hz⟩

private abbrev Table (k : ℕ) (A : List VariableSort) := W k ++ (A ++ W k)

private def tableKey {n k : ℕ} {A : List VariableSort}
    (j : Assignment n (W k)) (a : Assignment n A) (z : Assignment n (W k)) :
    Assignment n (Table k A) := Tuple.append (W k) j (Tuple.append A a z)

private def tableRen {k : ℕ} {A : List VariableSort}
    (j : Ren (W k) Γ) (a : Ren A Γ) (z : Ren (W k) Γ) : Ren (Table k A) Γ :=
  appendRen (W k) j (appendRen A a z)

@[simp] private theorem pull_tableRen {k n : ℕ} {A : List VariableSort}
    (j : Ren (W k) Γ) (a : Ren A Γ) (z : Ren (W k) Γ) (x : Assignment n Γ) :
    pull (Val := Value n) (tableRen j a z) x =
      tableKey (k := k) (pull j x) (pull a x) (pull z x) := by
  simp [tableRen, tableKey, pull_appendRen]

private def tableTime {k : ℕ} {A : List VariableSort} : Ren (W k) (Table k A) := leftPos
private def tableArg {k : ℕ} {A : List VariableSort} : Ren A (Table k A) :=
  fun i => rightPos (W k) (leftPos i)
private def tableValue {k : ℕ} {A : List VariableSort} : Ren (W k) (Table k A) :=
  fun i => rightPos (W k) (rightPos A i)

@[simp] private theorem pull_tableTime {k n : ℕ} {A : List VariableSort}
    (j : Assignment n (W k)) (a : Assignment n A) (z : Assignment n (W k)) :
    pull (Val := Value n) tableTime (tableKey (k := k) j a z) = j :=
  pull_leftPos ..

@[simp] private theorem pull_tableArg {k n : ℕ} {A : List VariableSort}
    (j : Assignment n (W k)) (a : Assignment n A) (z : Assignment n (W k)) :
    pull (Val := Value n) tableArg (tableKey (k := k) j a z) = a := by
  change pull (Val := Value n) (fun i => rightPos (W k) (leftPos i))
    (Tuple.append (W k) j (Tuple.append A a z)) = a
  rw [pull_through_right, pull_leftPos]

@[simp] private theorem pull_tableValue {k n : ℕ} {A : List VariableSort}
    (j : Assignment n (W k)) (a : Assignment n A) (z : Assignment n (W k)) :
    pull (Val := Value n) tableValue (tableKey (k := k) j a z) = z := by
  change pull (Val := Value n) (fun i => rightPos (W k) (rightPos A i))
    (Tuple.append (W k) j (Tuple.append A a z)) = z
  rw [pull_through_right, pull_rightPos]

private theorem tableKey_surj {k n : ℕ} {A : List VariableSort} (e : Assignment n (Table k A)) :
    ∃ j a z, e = tableKey (k := k) j a z := by
  refine ⟨pull tableTime e, pull tableArg e, pull tableValue e, ?_⟩
  unfold tableKey tableTime tableArg tableValue
  simp only [pull_comp]
  have h := append_split (Val := Value n) A (pull (rightPos (W k)) e)
  unfold splitTuple at h
  rw [h]
  exact (append_split (W k) e).symm

private def tableRow {k n : ℕ} {A : List VariableSort}
    (f : ℕ → Assignment n A → ℕ) (j : ℕ) : Set (Assignment n (A ++ W k)) :=
  {u | word (k+1) (pull (Val := Value n) (rightPos A) u) = f j (pull (Val := Value n) leftPos u)}

private abbrev tablePrefix {k n : ℕ} {A : List VariableSort}
    (f : ℕ → Assignment n A → ℕ) (j : ℕ) : Set (Assignment n (Table k A)) :=
  wordPrefix (tableRow f) j

@[simp] private theorem mem_tablePrefix {k n j₀ : ℕ} {A : List VariableSort}
    {f : ℕ → Assignment n A → ℕ} (j : Assignment n (W k)) (a : Assignment n A)
    (z : Assignment n (W k)) :
    tableKey (k := k) j a z ∈ tablePrefix f j₀ ↔
      word (k+1) j < j₀ ∧ word (k+1) z = f (word (k+1) j) a := by
  simp only [tableKey, wordPrefix, Set.mem_setOf_eq, pull_append, tableRow,
    pull_leftPos, pull_rightPos]

private def tableRead {k n : ℕ} {A : List VariableSort} (R : Set (Assignment n (Table k A)))
    (j : Assignment n (W k)) (a : Assignment n A) : ℕ :=
  pick (fun b => ∃ z, word (k+1) z = b ∧ tableKey (k := k) j a z ∈ R)

private theorem tableRead_prefix {k n j₀ : ℕ} {A : List VariableSort}
    {f : ℕ → Assignment n A → ℕ} (j : Assignment n (W k)) (a : Assignment n A)
    (hj : word (k+1) j < j₀) (hB : f (word (k+1) j) a < cap k n) :
    tableRead (tablePrefix f j₀) j a = f (word (k+1) j) a := by
  obtain ⟨z,hz⟩ := word_surj hB
  apply pick_unique
  · exact ⟨z,hz,(mem_tablePrefix ..).mpr ⟨hj,hz⟩⟩
  · rintro b ⟨v,hv,hr⟩
    exact hv.symm.trans ((mem_tablePrefix ..).mp hr).2

private theorem Num.read {k : ℕ} {A : List VariableSort} (R : Position (Table k A) Δ)
    (j : Ren (W k) Γ) (a : Ren A Γ) :
    Num k (fun {n} _ x r => tableRead (Tuple.get R r)
      (pull (Val := Value n) j x) (pull (Val := Value n) a x)) := by
  let wk : Ren Γ (W k ++ Γ) := rightPos (W k)
  apply (Num.choose k (Definable.relation R
    (tableRen (k := k) (fun i => wk (j i)) (fun i => wk (a i)) leftPos))).congr
  intro n G x r
  simp only [pull_tableRen, wk, pull_through_right, pull_leftPos, tableRead]

private theorem Definable.existsN (k : ℕ)
    (p : ∀ {n : ℕ}, SimpleGraph (Fin n) → Assignment n Γ → RelationAssignment n Δ → ℕ → Prop)
    (hp : Definable (Γ := W k ++ Γ) (fun {n} G x r =>
      p G (pull (Val := Value n) (rightPos (W k)) x) r (wordAt (k := k) leftPos x))) :
    Definable (fun {n} G x r => ∃ j < cap k n, p G x r j) := by
  apply (Definable.existsTuple hp).congr
  intro n G x r
  simp only [wordAt, pull_leftPos, pull_rightPos]
  exact ⟨fun ⟨a,h⟩ => ⟨_,word_lt_cap a,h⟩, fun ⟨j,hj,h⟩ => by
    obtain ⟨a,ha⟩ := word_surj hj
    exact ⟨a,ha.symm ▸ h⟩⟩

/-- A relation stores the values at all earlier times, with the input vertices
as additional coordinates. The predecessor entry enables the next update. -/
private theorem Definable.table {k : ℕ} {A : List VariableSort}
    (j : Ren (W k) Γ) (a : Ren A Γ) (z : Ren (W k) Γ)
    (F : ∀ {n : ℕ}, SimpleGraph (Fin n) → Assignment n Γ → RelationAssignment n Δ →
      ℕ → Assignment n A → ℕ)
    (U : ∀ {n : ℕ}, SimpleGraph (Fin n) → Assignment n Γ → RelationAssignment n Δ →
      Set (Assignment n (Table k A)) → Assignment n (W k) → Assignment n A → ℕ)
    (hB : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) x r j a, F G x r j a < cap k n)
    (hrec : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) x r l (q : Assignment n (W k)) a,
      word (k+1) q < l →
      U G x r (tablePrefix (F G x r) l) q a = F G x r (word (k+1) q + 1) a)
    (hbase : ∀ {Θ Ξ} (ρ : Ren Γ Θ) (σ : Ren Δ Ξ) (a : Ren A Θ) (z : Ren (W k) Θ),
      Definable (fun {n} G x r => wordAt (k := k) z x =
        F G (pull (Val := Value n) ρ x) (pull σ r) 0 (pull (Val := Value n) a x)))
    (hupdate : ∀ {Θ Ξ} (ρ : Ren Γ Θ) (σ : Ren Δ Ξ) (R : Position (Table k A) Ξ)
      (j : Ren (W k) Θ) (a : Ren A Θ) (z : Ren (W k) Θ),
      Definable (fun {n} G x r => wordAt (k := k) z x =
        U G (pull (Val := Value n) ρ x) (pull σ r) (Tuple.get R r)
          (pull (Val := Value n) j x) (pull (Val := Value n) a x))) :
    Definable (fun {n} G x r => wordAt (k := k) z x =
      F G x r (wordAt (k := k) j x) (pull (Val := Value n) a x)) := by
  let T := Table k A
  let C := T ++ Γ
  let t : Ren (W k) C := fun i => leftPos (tableTime (A := A) i)
  let v : Ren A C := fun i => leftPos (tableArg i)
  let y : Ren (W k) C := fun i => leftPos (tableValue (A := A) i)
  let wk : Ren Γ C := rightPos T
  let p : Ren (W k) (W k ++ C) := leftPos
  let sh : Ren C (W k ++ C) := rightPos (W k)
  let pv : Ren A (W k ++ C) := fun i => sh (v i)
  let σ : Ren Δ (T :: Δ) := fun i => .there i
  let has := Definable.existsTuple (A := W k) (Definable.relation (Δ := T :: Δ) Position.here
    (tableRen (k := k) (fun i => rightPos (W k) (p i)) (fun i => rightPos (W k) (pv i)) leftPos))
  let step := ((Definable.wordZero (k+1) t).and (hbase wk σ v y)).or
      (Definable.existsTuple (A := W k) (((Definable.wordNext (k+1) p (fun i => sh (t i))).and
        has).and (hupdate (fun i => sh (wk i)) σ Position.here p pv (fun i => sh (y i)))))
  apply (Definable.timed (k+1) (A ++ W k) (tableRen (k := k) j a z)
    (fun G x r => tableRow (F G x r)) step ?_).congr
  swap
  · intro n G x r l e
    obtain ⟨q,b,u,rfl⟩ := tableKey_surj e
    let e := tableKey (k := k) q b u
    let x' := Tuple.append T e x
    have ht : pull (Val := Value n) t x' = q :=
      (pull_through_left (tableTime (A := A)) e x).trans (pull_tableTime q b u)
    have hv : pull (Val := Value n) v x' = b :=
      (pull_through_left tableArg e x).trans (pull_tableArg q b u)
    have hy : pull (Val := Value n) y x' = u :=
      (pull_through_left (tableValue (A := A)) e x).trans (pull_tableValue q b u)
    have hx : pull (Val := Value n) wk x' = x := pull_rightPos T e x
    have hr : pull (Val := fun A => Set (Assignment n A)) σ (tablePrefix (F G x r) l, r) = r :=
      pull_id r
    simp only [p, sh, pv, wordAt, pull_through_right, pull_leftPos,
      pull_tableRen, pull_append, tableRow, Set.mem_setOf_eq]
    change ((word (k+1) (pull t x') = 0 ∧ word (k+1) (pull y x') =
          F G (pull wk x') (pull σ (tablePrefix (F G x r) l,r)) 0 (pull v x')) ∨
      ∃ pred : Assignment n (W k),
        (word (k+1) pred + 1 = word (k+1) (pull t x') ∧
          ∃ w : Assignment n (W k), tableKey (k := k) pred (pull v x') w ∈ tablePrefix (F G x r) l) ∧
        word (k+1) (pull y x') = U G (pull wk x') (pull σ (tablePrefix (F G x r) l,r))
          (tablePrefix (F G x r) l) pred (pull v x')) ↔ _
    simp only [ht, hv, hy, hx, hr, tableKey, pull_append, pull_rightPos, pull_leftPos]
    change ((word (k+1) q = 0 ∧ word (k+1) u = F G x r 0 b) ∨
      ∃ pred : Assignment n (W k),
        (word (k+1) pred + 1 = word (k+1) q ∧
          ∃ w : Assignment n (W k), tableKey (k := k) pred b w ∈ tablePrefix (F G x r) l) ∧
        word (k+1) u = U G x r (tablePrefix (F G x r) l) pred b) ↔
      word (k+1) q ≤ l ∧ word (k+1) u = F G x r (word (k+1) q) b
    simp only [mem_tablePrefix]
    constructor
    · rintro (⟨hq, hu⟩ | ⟨pred, ⟨ht, w, hw, _⟩, hu⟩)
      · exact ⟨by omega, hq.symm ▸ hu⟩
      · rw [hrec G x r l pred b hw, ht] at hu
        exact ⟨by omega, hu⟩
    · rintro ⟨hl, hu⟩
      rcases Nat.eq_zero_or_pos (word (k+1) q) with hq | hq
      · exact Or.inl ⟨hq, hq ▸ hu⟩
      · have hb := word_lt_cap q
        have hpre : word (k+1) q - 1 < cap k n := by omega
        obtain ⟨pred,hpred⟩ := word_surj hpre
        have hpred' : word (k+1) pred < l := by omega
        have ht : word (k+1) pred + 1 = word (k+1) q := by omega
        obtain ⟨w, hw⟩ := word_surj (hB G x r (word (k+1) pred) b)
        exact Or.inr ⟨pred, ⟨ht,w,hpred',hw⟩, by rw [hrec G x r l pred b hpred', ht, hu]⟩
  · intro n G x r
    simp only [pull_tableRen, tableKey, pull_append, tableRow, Set.mem_setOf_eq,
      pull_rightPos, pull_leftPos]

private theorem Num.table {k : ℕ} {A : List VariableSort}
    (j : Ren (W k) Γ) (a : Ren A Γ)
    (F : ∀ {n : ℕ}, SimpleGraph (Fin n) → Assignment n Γ → RelationAssignment n Δ →
      ℕ → Assignment n A → ℕ)
    (U : ∀ {n : ℕ}, SimpleGraph (Fin n) → Assignment n Γ → RelationAssignment n Δ →
      Set (Assignment n (Table k A)) → Assignment n (W k) → Assignment n A → ℕ)
    (hB : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) x r j a, F G x r j a < cap k n)
    (hrec : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) x r l (q : Assignment n (W k)) a,
      word (k+1) q < l →
      U G x r (tablePrefix (F G x r) l) q a = F G x r (word (k+1) q + 1) a)
    (hbase : ∀ {Θ Ξ} (ρ : Ren Γ Θ) (σ : Ren Δ Ξ) (a : Ren A Θ) (z : Ren (W k) Θ),
      Definable (fun {n} G x r => wordAt (k := k) z x =
        F G (pull (Val := Value n) ρ x) (pull σ r) 0 (pull (Val := Value n) a x)))
    (hupdate : ∀ {Θ Ξ} (ρ : Ren Γ Θ) (σ : Ren Δ Ξ) (R : Position (Table k A) Ξ)
      (j : Ren (W k) Θ) (a : Ren A Θ) (z : Ren (W k) Θ),
      Definable (fun {n} G x r => wordAt (k := k) z x =
        U G (pull (Val := Value n) ρ x) (pull σ r) (Tuple.get R r)
          (pull (Val := Value n) j x) (pull (Val := Value n) a x))) :
    Num k (fun {n} G x r => F G x r (wordAt (k := k) j x) (pull (Val := Value n) a x)) := by
  let wk : Ren Γ (W k ++ Γ) := rightPos (W k)
  refine ⟨fun G x r => hB G x r _ _, ?_⟩
  have hh := Definable.table (fun i => wk (j i)) (fun i => wk (a i)) leftPos
    (fun G x r => F G (pull (Val := Value _) wk x) r)
    (fun G x r => U G (pull (Val := Value _) wk x) r)
    (fun G x r => hB G _ r) (fun G x r => hrec G _ r)
    (fun ρ σ a z => (hbase (fun i => ρ (wk i)) σ a z).congr (by
      intro n G x r
      rw [pull_comp (Val := Value n) wk ρ]))
    (fun ρ σ R j a z => (hupdate (fun i => ρ (wk i)) σ R j a z).congr (by
      intro n G x r
      rw [pull_comp (Val := Value n) wk ρ]))
  apply hh.congr
  intro n G x r
  simp only [wordAt, pull_comp (Val := Value n) j wk, pull_comp (Val := Value n) a wk]
  rfl

private def tolN (n : ℕ) := (n^2 + 1) * (n + n^2)^2 + 1
private def scaleN (n : ℕ) := 2 * (n+1) * tolN n
private def boundN (n : ℕ) := n^2 * ((n+1) * scaleN n + 1)
private def cutN (n : ℕ) := (n+1) * (boundN n)^2 + 1

@[simp] private theorem cast_tolN (n : ℕ) : (tolN n : ℤ) = tolerance n := by
  simp [tolN, tolerance]

@[simp] private theorem cast_scaleN (n : ℕ) : (scaleN n : ℤ) = scale n := by
  simp [scaleN, scale]

@[simp] private theorem cast_boundN (n : ℕ) : (boundN n : ℤ) = weightBound n := by
  simp [boundN, weightBound]

@[simp] private theorem cast_cutN (n : ℕ) : (cutN n : ℤ) = cutScale n (weightBound n) := by
  simp [cutN, cutScale]

private theorem base_pow_le {b a c : ℕ} (hb : 1 ≤ b) (h : a ≤ c) : b^a ≤ b^c :=
  Nat.pow_le_pow_right hb h

private theorem pow_room (n a : ℕ) (hn : 0 < n) :
    (n+1)^a + 1 ≤ (n+1)^(a+1) := by
  rw [pow_succ, Nat.mul_succ]
  have h : 0 < (n+1)^a * n := Nat.mul_pos (by positivity) hn
  omega

private theorem scale_bounds {n : ℕ} (hn : 0 < n) :
    tolN n ≤ (n+1)^7 ∧ scaleN n ≤ (n+1)^9 := by
  let b := n+1
  have ha : n^2 + 1 ≤ b^2 := by dsimp [b]; nlinarith
  have hb : n + n^2 ≤ b^2 := by dsimp [b]; nlinarith
  have ht : tolN n ≤ b^7 := by
    calc
      tolN n ≤ b^2*(b^2)^2 + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul ha (Nat.pow_le_pow_left hb 2)) _
      _ = b^6 + 1 := by rw [← pow_mul, ← pow_add]
      _ ≤ b^7 := pow_room n 6 hn
  refine ⟨ht, ?_⟩
  calc
    scaleN n ≤ b*b*b^7 := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) ht
    _ = b^9 := by rw [← pow_two, ← pow_add]

private theorem tie_bound {n : ℕ} (hn : 0 < n) :
    (n+1)*scaleN n + 1 ≤ (n+1)^11 := by
  let b := n+1
  calc
    b * scaleN n + 1 ≤ b*b^9 + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (scale_bounds hn).2) _
    _ = b^10 + 1 := by rw [← pow_succ']
    _ ≤ b^11 := pow_room n 10 hn

private theorem boundN_bound {n : ℕ} (hn : 0 < n) : boundN n ≤ (n+1)^13 := by
  calc
    boundN n ≤ (n+1)^2 * (n+1)^11 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_succ n) 2) (tie_bound hn)
    _ = _ := by rw [← pow_add]

private theorem cutN_bound {n : ℕ} (hn : 0 < n) : cutN n ≤ (n+1)^28 := by
  let b := n+1
  calc
    cutN n ≤ b*(b^13)^2 + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (boundN_bound hn) 2)) _
    _ = b^27 + 1 := by rw [← pow_mul, ← pow_succ']
    _ ≤ b^28 := pow_room n 27 hn

private theorem room {k n a : ℕ} (hk : 63 ≤ k) (hn : 0 < n) (ha : a ≤ 63) :
    (n+1)^a < cap k n := by
  unfold cap
  exact pow_lt_pow_right₀ (by omega) (by omega)

private theorem add_room {k n a : ℕ} (hk : 63 ≤ k) (hn : 0 < n) (ha : a < 63)
    {x y : ℕ} (hx : x ≤ (n+1)^a) (hy : y ≤ (n+1)^a) : x+y < cap k n := by
  apply lt_of_le_of_lt _ (room hk hn (show a+1 ≤ 63 by omega))
  rw [pow_succ]
  exact (Nat.add_le_add hx hy).trans (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ (by omega))

private theorem sum_bound {n a : ℕ} {f : Fin n → ℕ} (hf : ∀ i, f i ≤ (n+1)^a) :
    (∑ i, f i) ≤ (n+1)^(a+1) := by
  rw [pow_succ']
  apply (Finset.sum_le_sum (g := fun _ => (n+1)^a) (fun i _ => hf i)).trans
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (Nat.le_succ _)

private theorem sum_pair_bound {n a : ℕ} {f : Fin n × Fin n → ℕ} (hf : ∀ e, f e ≤ (n+1)^a) :
    (∑ e, f e) ≤ (n+1)^(a+2) := by
  rw [Fintype.sum_prod_type]
  exact sum_bound (fun u => sum_bound (fun v => hf (u,v)))

private theorem cast_roundsN (n : ℕ) : cutRounds n (weightBound n) = n * (cutN n)^2 := by
  simp [cutRounds, ← cast_cutN]

private theorem cutRounds_room {k n : ℕ} (hk : 63 ≤ k) (hn : 0 < n) :
    cutRounds n (weightBound n) < cap k n := by
  rw [cast_roundsN]
  apply lt_of_le_of_lt _ (room hk hn (show 57 ≤ 63 by decide))
  calc
    n * cutN n ^ 2 ≤ (n+1)*((n+1)^28)^2 :=
      Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_left (cutN_bound hn) 2)
    _ = _ := by rw [← pow_mul, ← pow_succ']

private theorem npos {n : ℕ} (v : Fin n) : 0 < n := Nat.zero_lt_of_lt v.isLt

private theorem Num.unsat {k : ℕ} {f : ModelNum Γ Δ}
    (hf : Num k (fun {n} G x r => sat k n (f G x r)))
    (hb : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) x r, f G x r < cap k n) : Num k f :=
  hf.congr (fun G x r => sat_eq (hb G x r))

private theorem Num.addExact {k : ℕ} {f g : ModelNum Γ Δ} (hf : Num k f) (hg : Num k g)
    (hb : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) x r, f G x r + g G x r < cap k n) :
    Num k (fun {n} G x r => f G x r + g G x r) :=
  (hf.add hg).unsat hb

private theorem Num.mulExact {k : ℕ} {f g : ModelNum Γ Δ} (hf : Num k f) (hg : Num k g)
    (hb : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) x r, f G x r * g G x r < cap k n) :
    Num k (fun {n} G x r => f G x r * g G x r) :=
  (hf.mul hg).unsat hb

private theorem Num.oneExact {k : ℕ} (hk : 63 ≤ k) (u : Position .vertex Γ) :
    Num (Γ := Γ) (Δ := Δ) k (fun _ _ _ => 1) :=
  (Num.one k).unsat (fun G x r => room hk (npos (vertexAt u x)) (a := 0) (by decide))

private theorem Num.tol {k : ℕ} (hk : 63 ≤ k) (u : Position .vertex Γ) :
    Num (Γ := Γ) (Δ := Δ) k (fun {n} _ _ _ => tolN n) := by
  have nn := Num.size (Γ := Γ) (Δ := Δ) k
  have oo := Num.oneExact (Δ := Δ) hk u
  have hh {n : ℕ} (x : Assignment n Γ) := npos (vertexAt u x)
  have nx {n : ℕ} : n*n ≤ (n+1)^2 := by nlinarith
  have h2 := nn.mulExact nn (fun G x r => nx.trans_lt (room hk (hh x) (by decide)))
  have ha := h2.addExact oo (fun {n} G x r => by
    apply lt_of_le_of_lt _ (room hk (hh x) (a := 2) (by decide))
    nlinarith)
  have hb := nn.addExact h2 (fun {n} G x r => by
    apply lt_of_le_of_lt _ (room hk (hh x) (a := 2) (by decide))
    nlinarith)
  have hb2 := hb.mulExact hb (fun {n} G x r => by
    have h : n+n*n ≤ (n+1)^2 := by nlinarith
    have := Nat.mul_le_mul h h
    rw [← pow_add] at this
    exact this.trans_lt (room hk (hh x) (a := 4) (by decide)))
  have hc := ha.mulExact hb2 (fun {n} G x r => by
    have h : n+n*n ≤ (n+1)^2 := by nlinarith
    have h' : n*n+1 ≤ (n+1)^2 := by nlinarith
    have := Nat.mul_le_mul h' (Nat.mul_le_mul h h)
    rw [← pow_add, ← pow_add] at this
    exact this.trans_lt (room hk (hh x) (a := 6) (by decide)))
  apply (hc.addExact oo (fun {n} G x r => ?_)).congr (by intro n G x r; simp [tolN, pow_two])
  simpa only [tolN, pow_two] using (scale_bounds (hh x)).1.trans_lt (room hk (hh x) (a := 7) (by decide))

private theorem Num.baseN {k : ℕ} (hk : 63 ≤ k) (u : Position .vertex Γ) :
    Num (Γ := Γ) (Δ := Δ) k (fun {n} _ _ _ => n+1) :=
  (Num.size k).addExact (Num.oneExact hk u)
    (fun G x r => by simpa only [pow_one] using room hk (npos (vertexAt u x)) (a := 1) (by decide))

private theorem Num.scale {k : ℕ} (hk : 63 ≤ k) (u : Position .vertex Γ) :
    Num (Γ := Γ) (Δ := Δ) k (fun {n} _ _ _ => scaleN n) := by
  have h {n : ℕ} (x : Assignment n Γ) := npos (vertexAt u x)
  have o := Num.oneExact (Δ := Δ) hk u
  have t := o.addExact o (fun {n} G x r =>
    (show 1+1 ≤ n+1 by have := h x; omega).trans_lt
      (by simpa only [pow_one] using room hk (h x) (a := 1) (by decide)))
  have tb := t.mulExact (Num.baseN hk u) (fun {n} G x r => by
    apply lt_of_le_of_lt _ (room hk (h x) (a := 2) (by decide))
    have := h x
    nlinarith)
  exact tb.mulExact (Num.tol hk u)
    (fun G x r => (scale_bounds (h x)).2.trans_lt (room hk (h x) (a := 9) (by decide)))

private theorem Num.cutScaleN {k : ℕ} (hk : 63 ≤ k) (u : Position .vertex Γ) :
    Num (Γ := Γ) (Δ := Δ) k (fun {n} _ _ _ => cutN n) := by
  have h {n : ℕ} (x : Assignment n Γ) := npos (vertexAt u x)
  have o := Num.oneExact (Δ := Δ) hk u
  have b := Num.baseN (Δ := Δ) hk u
  have ns := Num.size (Γ := Γ) (Δ := Δ) k
  have n2 := ns.mulExact ns (fun {n} G x r =>
    (show n*n ≤ (n+1)^2 by nlinarith).trans_lt (room hk (h x) (by decide)))
  have q := b.mulExact (Num.scale hk u) (fun G x r =>
    (Nat.le_succ _).trans_lt ((tie_bound (h x)).trans_lt (room hk (h x) (by decide))))
  have q1 := q.addExact o (fun G x r =>
    (tie_bound (h x)).trans_lt (room hk (h x) (by decide)))
  have w : Num (Γ := Γ) (Δ := Δ) k (fun {n} _ _ _ => boundN n) :=
    (n2.mulExact q1 (fun {n} G x r => by
      simpa only [boundN, pow_two] using
        (boundN_bound (h x)).trans_lt (room hk (h x) (a := 13) (by decide)))).congr
        (by intro n G x r; simp [boundN, pow_two])
  have w2 := w.mulExact w (fun {n} G x r => by
    have := Nat.mul_le_mul (boundN_bound (h x)) (boundN_bound (h x))
    rw [← pow_add] at this
    exact this.trans_lt (room hk (h x) (a := 26) (by decide)))
  have d := b.mulExact w2 (fun {n} G x r => by
    have hd : (n+1)*(boundN n * boundN n) ≤ cutN n := by
      simp only [cutN, pow_two]
      exact Nat.le_succ _
    exact hd.trans_lt ((cutN_bound (h x)).trans_lt (room hk (h x) (a := 28) (by decide))))
  exact (d.addExact o (fun {n} G x r => by
    simpa only [cutN, pow_two] using (cutN_bound (h x)).trans_lt
      (room hk (h x) (a := 28) (by decide)))).congr (by intro n G x r; simp [cutN, pow_two])

variable {Θ : List VariableSort} {Ξ : List (List VariableSort)}

private theorem vertexAt_pull {n : ℕ} (u : Position .vertex Γ) (ρ : Ren Γ Θ)
    (x : Assignment n Θ) : vertexAt u (pull (Val := Value n) ρ x) = vertexAt (ρ u) x :=
  get_pull (Val := Value n) ρ x u

private def vRen (v : Position .vertex Θ) (ρ : Ren Γ Θ) : Ren (.vertex :: Γ) Θ
  | _, .here => v
  | _, .there i => ρ i

private def singleV (v : Position .vertex Γ) : Ren [.vertex] Γ
  | _, .here => v
  | _, .there i => nomatch i

private def pairV (u v : Position .vertex Γ) : Ren [.vertex, .vertex] Γ := vRen u (singleV v)

@[simp] private theorem pull_vRen {n : ℕ} (v : Position .vertex Θ) (ρ : Ren Γ Θ)
    (x : Assignment n Θ) :
    pull (Val := Value n) (vRen v ρ) x = (vertexAt v x, pull ρ x) := rfl

@[simp] private theorem pull_singleV {n : ℕ} (v : Position .vertex Γ) (x : Assignment n Γ) :
    pull (Val := Value n) (singleV v) x = (vertexAt v x, ()) := rfl

@[simp] private theorem pull_pairV {n : ℕ} (u v : Position .vertex Γ) (x : Assignment n Γ) :
    pull (Val := Value n) (pairV u v) x = (vertexAt u x, vertexAt v x, ()) := rfl

private theorem Definable.xor {p q : ModelPred Γ Δ} (hp : Definable p) (hq : Definable q) :
    Definable (fun G x r => ¬ (p G x r ↔ q G x r)) :=
  ((hp.and hq.not).or (hq.and hp.not)).congr (by intro n G x r; tauto)

private abbrev Weight (Γ : List VariableSort) (Δ : List (List VariableSort)) :=
  ∀ {n : ℕ}, SimpleGraph (Fin n) → Assignment n Γ → RelationAssignment n Δ → Fin n × Fin n → ℕ

private def WeightDef (k : ℕ) (f : Weight Γ Δ) : Prop :=
  ∀ {Θ Ξ} (ρ : Ren Γ Θ) (σ : Ren Δ Ξ) (u v : Position .vertex Θ),
    Num k (fun {n} G x r => f G (pull (Val := Value n) ρ x) (pull σ r) (vertexAt u x,vertexAt v x))

private def WeightOK (f : Weight Γ Δ) : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)) x r e, f G x r e ≤ scaleN n

private theorem WeightDef.subst {k : ℕ} {f : Weight Γ Δ} (hf : WeightDef k f)
    (ρ : Ren Γ Θ) (σ : Ren Δ Ξ) :
    WeightDef k (fun {n} G x r e => f G (pull (Val := Value n) ρ x) (pull σ r) e) := by
  intro Ω Ψ ρ' σ' u v
  apply (hf (fun i => ρ' (ρ i)) (fun i => σ' (σ i)) u v).congr
  intro n G x r
  simp only [pull_comp (Val := Value n) ρ ρ',
    pull_comp (Val := fun A => Set (Assignment n A)) σ σ']

private theorem WeightDef.applyAt {k : ℕ} {f : Weight Γ Δ} (hf : WeightDef k f)
    (u v : Position .vertex Γ) :
    Num k (fun {n} G x r => f G x r (vertexAt u x,vertexAt v x)) :=
  (hf (fun i => i) (fun i => i) u v).congr (by intro n G x r; simp only [pull_id])

private theorem Num.sumExact {k : ℕ} {f : ModelNum (.vertex :: Γ) Δ} (hf : Num k f)
    (hb : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) x r, (∑ v : Fin n, f G (v,x) r) < cap k n) :
    Num k (fun {n} G x r => ∑ v : Fin n, f G (v,x) r) :=
  (Num.sum k hf).unsat hb

private theorem Num.sumPairs {k : ℕ} {f : Weight Γ Δ} (hf : WeightDef k f)
    (hb : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) x r, (∑ e, f G x r e) < cap k n) :
    Num k (fun {n} G x r => ∑ e, f G x r e) := by
  have hh (n : ℕ) (G : SimpleGraph (Fin n)) (x : Assignment n Γ) (r : RelationAssignment n Δ) :
      (∑ u, ∑ v, f G x r (u,v)) < cap k n := by
    rw [← Fintype.sum_prod_type]
    exact hb G x r
  have h := hf (Θ := .vertex :: .vertex :: Γ) (Ξ := Δ) (fun i => .there (.there i))
    (fun i => i) (.there .here) .here
  have h' : Num (Γ := .vertex :: .vertex :: Γ) (Δ := Δ) k (fun {n} G x r =>
      f G x.2.2 r ((x.2.1 : Fin n),(x.1 : Fin n))) := h.congr (by
    intro n G x r
    rcases x with ⟨v,u,x⟩
    change f G (pull (Val := Value n) (rightPos [VariableSort.vertex,VariableSort.vertex])
      (Tuple.append [.vertex,.vertex] (v,u,()) x)) (pull (fun i => i) r) (u,v) = _
    rw [pull_rightPos (Val := Value n) [VariableSort.vertex,VariableSort.vertex]
      (show Assignment n [.vertex,.vertex] from (v,u,())) x, pull_id])
  have hs := h'.sumExact (fun {n} G x r => by
    let u : Fin n := x.1
    let y : Assignment n Γ := x.2
    change (∑ v : Fin n, f G y r (u,v)) < cap k n
    exact (Finset.single_le_sum (f := fun u : Fin n => ∑ v : Fin n, f G y r (u,v))
      (fun a _ => Nat.zero_le _) (Finset.mem_univ u)).trans_lt (hh n G y r))
  exact (hs.sumExact (fun G x r => hh _ G x r)).congr (by
    intro n G x r
    change (∑ u : Fin n, ∑ v : Fin n, f G x r (u,v)) = ∑ e, f G x r e
    exact (Fintype.sum_prod_type (f G x r)).symm)

private theorem Num.rounds {k : ℕ} (hk : 63 ≤ k) (s : Position .vertex Γ) :
    Num (Γ := Γ) (Δ := Δ) k (fun {n} _ _ _ => cutRounds n (weightBound n)) := by
  have hh {n : ℕ} (x : Assignment n Γ) := npos (vertexAt s x)
  have D := Num.cutScaleN (Δ := Δ) hk s
  have D2 := D.mulExact D (fun {n} G x r => by
    have := Nat.mul_le_mul (cutN_bound (hh x)) (cutN_bound (hh x))
    rw [← pow_add] at this
    exact this.trans_lt (room hk (hh x) (a := 56) (by decide)))
  exact ((Num.size k).mulExact D2 (fun {n} G x r => by
    simpa only [cast_roundsN, pow_two] using cutRounds_room hk (hh x))).congr
    (by intro n G x r; simp [cast_roundsN, pow_two])

private def cutTerm {n : ℕ} (w : Fin n × Fin n → ℕ) (t : Fin n) (e : Fin n × Fin n) :=
  (n+1)*w e + if e.2 = t then 1 else 0

private theorem cutTerm_bound {n : ℕ} {w : Fin n × Fin n → ℕ}
    (hw : ∀ e, w e ≤ scaleN n) (t : Fin n) (e : Fin n × Fin n) :
    cutTerm w t e ≤ (n+1)^11 :=
  (Nat.add_le_add (Nat.mul_le_mul_left _ (hw e)) (by split <;> decide)).trans
    (tie_bound (npos t))

private theorem Num.cutTermDef {k : ℕ} (hk : 63 ≤ k) {w : Weight Γ Δ}
    (hw : WeightDef k w) (hb : WeightOK w) (t u v : Position .vertex Γ) :
    Num k (fun {n} G x r => cutTerm (w G x r) (vertexAt t x) (vertexAt u x,vertexAt v x)) := by
  have h {n : ℕ} (x : Assignment n Γ) := npos (vertexAt t x)
  have m := (Num.baseN (Δ := Δ) hk t).mulExact (hw.applyAt u v) (fun {n} G x r => by
    apply lt_of_le_of_lt _ (room hk (h x) (a := 11) (by decide))
    exact (Nat.le_succ _).trans ((Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (hb G x r _)) 1).trans (tie_bound (h x))))
  have d := Num.ite (Definable.eq (Δ := Δ) v t) (Num.oneExact hk t) (Num.zero k)
  have ha := m.addExact d (fun {n} G x r => by
    apply lt_of_le_of_lt _ (room hk (h x) (a := 11) (by decide))
    apply le_trans (b := (n+1)*scaleN n+1) _ (tie_bound (h x))
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (hb G x r _)) (by
      change (if Tuple.get v x = Tuple.get t x then 1 else 0) ≤ 1
      split <;> decide))
  exact ha.congr (by
    intro n G x r
    unfold Logic.cutTerm
    split_ifs <;> first | rfl | contradiction)


private def loadSide {n : ℕ} (p : Fin n → ℕ) (i : Fin n) (e : Fin n × Fin n) (pos : Bool) : Prop :=
  if pos then (e.1 = i ∧ p e.2 < p e.1) ∨ (e.2 = i ∧ p e.1 < p e.2)
  else (e.1 = i ∧ p e.1 < p e.2) ∨ (e.2 = i ∧ p e.2 < p e.1)

private def load {n : ℕ} (w : Fin n × Fin n → ℕ) (p : Fin n → ℕ) (t i : Fin n) (pos : Bool) :=
  ∑ e, if loadSide p i e pos then cutTerm w t e else 0

private theorem load_bound {n : ℕ} {w : Fin n × Fin n → ℕ}
    (hw : ∀ e, w e ≤ scaleN n) (p : Fin n → ℕ) (t i : Fin n) (b : Bool) :
    load w p t i b ≤ (n+1)^13 :=
  sum_pair_bound fun e => by
    split
    · exact cutTerm_bound hw t e
    · exact Nat.zero_le _

private abbrev Potential (Γ : List VariableSort) (Δ : List (List VariableSort)) :=
  ∀ {n : ℕ}, SimpleGraph (Fin n) → Assignment n Γ → RelationAssignment n Δ → Fin n → ℕ

private def PotentialDef (k : ℕ) (f : Potential Γ Δ) : Prop :=
  ∀ {Θ Ξ} (ρ : Ren Γ Θ) (σ : Ren Δ Ξ) (u : Position .vertex Θ),
    Num k (fun {n} G x r => f G (pull (Val := Value n) ρ x) (pull σ r) (vertexAt u x))

private theorem PotentialDef.applyAt {k : ℕ} {f : Potential Γ Δ} (hf : PotentialDef k f)
    (u : Position .vertex Γ) :
    Num k (fun {n} G x r => f G x r (vertexAt u x)) :=
  (hf (fun i => i) (fun i => i) u).congr (by intro n G x r; simp only [pull_id])

private theorem Num.load {k : ℕ} (hk : 63 ≤ k) {w : Weight Γ Δ} {p : Potential Γ Δ}
    (hw : WeightDef k w) (hb : WeightOK w) (hp : PotentialDef k p)
    (t i : Position .vertex Γ) (b : Bool) :
    Num k (fun {n} G x r => load (w G x r) (p G x r) (vertexAt t x) (vertexAt i x) b) := by
  apply Num.sumPairs
  · intro Θ Ξ ρ σ u v
    let Wt : Weight Θ Ξ := fun {n} G x r => w G (pull (Val := Value n) ρ x) (pull σ r)
    have hWt : WeightDef k Wt := hw.subst ρ σ
    have hb' : WeightOK Wt := fun G x r => hb G _ _
    have c := Num.cutTermDef hk hWt hb' (ρ t) u v
    have hu := hp ρ σ u
    have hv := hp ρ σ v
    have h1 := Definable.eq (Δ := Ξ) u (ρ i)
    have h2 := Definable.eq (Δ := Ξ) v (ρ i)
    cases b
    · apply (Num.ite ((h1.and (Definable.numLt hu hv)).or (h2.and (Definable.numLt hv hu)))
        c (Num.zero k)).congr
      intro n G x r
      simp only [loadSide, Bool.false_eq_true, if_false, vertexAt, ← get_pull]
      rfl
    · apply (Num.ite ((h1.and (Definable.numLt hv hu)).or (h2.and (Definable.numLt hu hv)))
        c (Num.zero k)).congr
      intro n G x r
      simp only [loadSide, if_true, vertexAt, ← get_pull]
      rfl
  · intro n G x r
    exact (load_bound (hb G x r) (p G x r) (vertexAt t x) (vertexAt i x) b).trans_lt
      (room hk (npos (vertexAt i x)) (a := 13) (by decide))

private def cutNext {n : ℕ} (w : Fin n × Fin n → ℕ) (s t : Fin n) (p : Fin n → ℕ) (i : Fin n) :=
  if s = t then 0 else if i = s then cutN n else if i = t then 0
    else min (cutN n) (p i + load w p t i false - load w p t i true)

private theorem Num.cutNext {k : ℕ} (hk : 63 ≤ k) {w : Weight Γ Δ} {p : Potential Γ Δ}
    (hw : WeightDef k w) (hb : WeightOK w) (hp : PotentialDef k p)
    (hB : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) x r i, p G x r i ≤ cutN n)
    (s t i : Position .vertex Γ) :
    Num k (fun {n} G x r => cutNext (w G x r) (vertexAt s x) (vertexAt t x)
      (p G x r) (vertexAt i x)) := by
  have h {n : ℕ} (x : Assignment n Γ) := npos (vertexAt i x)
  have hn := Num.load hk hw hb hp t i false
  have ha := (hp.applyAt i).addExact hn (fun {n} G x r =>
    add_room hk (h x) (a := 28) (by decide)
      ((hB G x r _).trans (cutN_bound (h x)))
      ((load_bound (hb G x r) (p G x r) (vertexAt t x) (vertexAt i x) false).trans
        (base_pow_le (by omega) (by decide))))
  have hd := Num.cutScaleN (Δ := Δ) hk i
  have hz := Num.zero (Γ := Γ) (Δ := Δ) k
  apply (Num.ite (Definable.eq s t) hz (Num.ite (Definable.eq i s) hd
    (Num.ite (Definable.eq i t) hz (hd.min (ha.sub (Num.load hk hw hb hp t i true)))))).congr
  intro n G x r
  unfold Logic.cutNext
  split_ifs <;> first | rfl | contradiction


private theorem cast_load {n : ℕ} (w : Fin n × Fin n → ℕ) (p : Fin n → ℕ) (t i : Fin n) :
    ((load w p t i true : ℕ) : ℤ) - (load w p t i false : ℕ) =
    cutGradient (tieWeights (Int.ofNat ∘ w) t) (Int.ofNat ∘ p) i := by
  simp only [load, Nat.cast_sum, ← Finset.sum_sub_distrib, cutGradient]
  apply Finset.sum_congr rfl
  rintro ⟨u,v⟩ _
  have hw : ((cutTerm w t (u,v) : ℕ) : ℤ) = tieWeights (Int.ofNat ∘ w) t (u,v) := by
    simp only [cutTerm, tieWeights, Fintype.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
      Function.comp_apply, Prod.snd]
    split <;> simp
  have hz : (p u : ℤ) = Int.ofNat (p u) := rfl
  have hz' : (p v : ℤ) = Int.ofNat (p v) := rfl
  simp only [loadSide, if_true, Bool.false_eq_true, if_false, Function.comp_apply,
    ← hz, ← hz']
  rw [← hw]
  rcases lt_trichotomy (p u) (p v) with hp | hp | hp
  · have hh := Int.ofNat_lt.mpr hp
    have hs : sign ((p u : ℤ) - (p v : ℤ)) = -1 := by
      unfold sign
      rw [if_neg (by omega), if_pos (by omega)]
    rw [hs]
    by_cases h1 : u = i <;> by_cases h2 : v = i <;>
      have hp' := hp <;> (try simp [h1,h2] at hp') <;>
      simp [h1, h2, hp', hp'.not_gt] <;> ring
  · have hs : sign ((p u : ℤ) - (p v : ℤ)) = 0 := by
      simp [hp, sign]
    rw [hs]
    simp [hp]
  · have hh := Int.ofNat_lt.mpr hp
    have hs : sign ((p u : ℤ) - (p v : ℤ)) = 1 := by
      unfold sign
      rw [if_pos (by omega)]
    rw [hs]
    by_cases h1 : u = i <;> by_cases h2 : v = i <;>
      have hp' := hp <;> (try simp [h1,h2] at hp') <;>
      simp [h1, h2, hp', hp'.not_gt] <;> ring

private def potentialState {n : ℕ} (w : Fin n × Fin n → ℕ) (s t : Fin n) (j : ℕ) (i : Fin n) :=
  if s = t then 0 else (cutState (weightBound n) (Int.ofNat ∘ w) s t j i).toNat

private theorem potentialState_bound {n : ℕ} (w : Fin n × Fin n → ℕ) (s t : Fin n) (j : ℕ) (i : Fin n) :
    potentialState w s t j i ≤ cutN n := by
  by_cases h : s = t
  · simp [potentialState, h]
  · have hh := (cutState_bounds (weightBound n) (Int.ofNat ∘ w) h j i).2
    rw [Fintype.card_fin] at hh
    have h' : cutUpper (cutScale n (weightBound n)) t i ≤ (cutN n : ℤ) := by
      unfold cutUpper
      split
      · exact Int.natCast_nonneg _
      · exact (cast_cutN n).symm.le
    have hh' := Int.toNat_le_toNat (hh.trans h')
    simpa only [potentialState, if_neg h, Int.toNat_natCast] using hh'

private theorem cast_potentialState {n : ℕ} (w : Fin n × Fin n → ℕ) {s t : Fin n}
    (h : s ≠ t) (j : ℕ) (i : Fin n) :
    (potentialState w s t j i : ℤ) = cutState (weightBound n) (Int.ofNat ∘ w) s t j i := by
  simp only [potentialState, if_neg h]
  apply Int.toNat_of_nonneg
  exact (show 0 ≤ cutLower (cutScale (Fintype.card (Fin n)) (weightBound n)) s i by
    simp only [Fintype.card_fin, ← cast_cutN]
    unfold cutLower
    split
    · exact Int.natCast_nonneg _
    · exact le_rfl).trans
      (cutState_bounds (weightBound n) (Int.ofNat ∘ w) h j i).1

private theorem potentialState_zero {n : ℕ} (w : Fin n × Fin n → ℕ) (s t i : Fin n) :
    potentialState w s t 0 i = if s = t then 0 else if i = s then cutN n else 0 := by
  by_cases h : s = t
  · simp [potentialState, h]
  · simp only [potentialState, if_neg h, cutState, Function.iterate_zero, id_eq, cutLower,
      Fintype.card_fin]
    split
    · exact congrArg Int.toNat (cast_cutN n).symm
    · rfl

private theorem potentialState_succ {n : ℕ} (w : Fin n × Fin n → ℕ) (s t i : Fin n) (j : ℕ) :
    cutNext w s t (potentialState w s t j) i = potentialState w s t (j+1) i := by
  by_cases h : s = t
  · simp [cutNext, potentialState, h]
  unfold cutNext
  rw [if_neg h]
  apply Int.ofNat_inj.mp
  rw [cast_potentialState w h]
  have hs : cutState (weightBound n) (Int.ofNat ∘ w) s t (j+1) =
      cutStep (cutScale (Fintype.card (Fin n)) (weightBound n)) (tieWeights (Int.ofNat ∘ w) t) s t
        (cutState (weightBound n) (Int.ofNat ∘ w) s t j) :=
    Function.iterate_succ_apply' ..
  rw [hs, cutStep, Fintype.card_fin, ← cast_cutN]
  have hp : Int.ofNat ∘ potentialState w s t j = cutState (weightBound n) (Int.ofNat ∘ w) s t j :=
    funext (cast_potentialState w h j)
  have hg := cast_load w (potentialState w s t j) t i
  rw [hp] at hg
  rw [← hg, ← cast_potentialState w h j i]
  by_cases hi : i = s
  · have hit : i ≠ t := fun ht => h (hi.symm.trans ht)
    simp only [if_pos hi, cutLower, cutUpper, if_neg hit, clip]
    exact (max_eq_left (min_le_left ..)).symm
  · by_cases ht : i = t
    · simp only [cutLower, cutUpper, if_neg hi, if_pos ht, clip, Nat.cast_zero]
      exact (max_eq_left (min_le_left (0 : ℤ) _)).symm
    · simp only [hi, ht, if_false, cutLower, cutUpper, clip, Nat.cast_min]
      by_cases hl : load w (potentialState w s t j) t i true ≤
          potentialState w s t j i + load w (potentialState w s t j) t i false
      · rw [Nat.cast_sub hl, Nat.cast_add]
        omega
      · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hl)]
        have hD : 0 ≤ (cutN n : ℤ) := Int.natCast_nonneg _
        omega

private theorem Num.cutPotential {k : ℕ} (hk : 63 ≤ k) {w : Weight Γ Δ}
    (hw : WeightDef k w) (hb : WeightOK w) (s t i : Position .vertex Γ) (j : Ren (W k) Γ) :
    Num k (fun {n} G x r => potentialState (w G x r) (vertexAt s x) (vertexAt t x)
      (wordAt (k := k) j x) (vertexAt i x)) := by
  let F := fun {n : ℕ} (G : SimpleGraph (Fin n)) (x : Assignment n Γ) (r : RelationAssignment n Δ)
    (m : ℕ) (a : Assignment n [.vertex]) =>
      potentialState (w G x r) (vertexAt s x) (vertexAt t x) m a.1
  let U := fun {n : ℕ} (G : SimpleGraph (Fin n)) (x : Assignment n Γ) (r : RelationAssignment n Δ)
    (R : Set (Assignment n (Table k [.vertex]))) (q : Assignment n (W k)) (a : Assignment n [.vertex]) =>
      Logic.cutNext (w G x r) (vertexAt s x) (vertexAt t x)
        (fun v => Min.min (cutN n) (tableRead R q (v,()))) a.1
  have hB : ∀ {n} (G : SimpleGraph (Fin n)) x r j a, F G x r j a < cap k n := by
    intro n G x r j a
    exact (potentialState_bound ..).trans_lt
      ((cutN_bound (npos a.1)).trans_lt (room hk (npos a.1) (a := 28) (by decide)))
  apply (Num.table j (singleV i) F U hB ?_ ?_ ?_).congr
  · intro n G x r
    simp only [pull_singleV, F]
  · intro n G x r l q a hq
    have hv (v : Fin n) :
        Min.min (cutN n) (tableRead (tablePrefix (F G x r) l) q (v,())) =
          potentialState (w G x r) (vertexAt s x) (vertexAt t x) (word (k+1) q) v := by
      rw [tableRead_prefix (A := [.vertex]) q (v,()) hq (hB G x r _ _)]
      exact min_eq_right (potentialState_bound ..)
    simp only [U, F, hv]
    exact potentialState_succ _ _ _ a.1 _
  · intro Θ Ξ ρ σ a z
    let v := a Position.here
    let c := Num.cutScaleN (Δ := Ξ) hk v
    let o := Num.zero (Γ := Θ) (Δ := Ξ) k
    apply ((Num.ite (Definable.eq (ρ s) (ρ t)) o (Num.ite (Definable.eq v (ρ s)) c o)).atWord
      (fun i => i) (fun i => i) z).congr
    intro n G x r
    have ha : (pull (Val := Value n) a x).1 = vertexAt v x := rfl
    simp only [pull_id, F, ha, vertexAt_pull]
    with_unfolding_all rw [potentialState_zero]
    split_ifs <;> first | rfl | contradiction
  · intro Θ Ξ ρ σ R q a z
    let v := a Position.here
    let p : Potential Θ Ξ := fun {n} _ x r i =>
      Min.min (cutN n) (tableRead (Tuple.get R r) (pull (Val := Value n) q x) (i,()))
    have hp : PotentialDef k p := by
      intro Ω Ψ ρ' σ' u
      apply ((Num.cutScaleN (Δ := Ψ) hk u).min
        (Num.read (σ' R) (fun i => ρ' (q i)) (singleV u))).congr
      intro n G x r
      simp only [p, pull_comp (Val := Value n) q ρ', pull_singleV, get_pull]
      rfl
    let w' : Weight Θ Ξ := fun {n} G x r => w G (pull (Val := Value n) ρ x) (pull σ r)
    have hw' : WeightDef k w' := hw.subst ρ σ
    apply ((Num.cutNext (w := w') (p := p) hk hw' (fun G x r => hb G _ _) hp
      (fun G x r i => min_le_left ..) (ρ s) (ρ t) v).atWord (fun i => i) (fun i => i) z).congr
    intro n G x r
    have ha : (pull (Val := Value n) a x).1 = vertexAt v x := rfl
    simp only [pull_id, U, ha, p, w', vertexAt_pull]
    try rfl

private def cutVal {n : ℕ} (w : Fin n × Fin n → ℕ) (P : Fin n → Prop) : ℕ :=
  ∑ e, if ¬ (P e.1 ↔ P e.2) then w e else 0

private theorem cast_cutVal {n : ℕ} (w : Fin n × Fin n → ℕ) (P : Fin n → Prop)
    (C : Finset (Fin n)) (h : ∀ v, v ∈ C ↔ P v) :
    (cutVal w P : ℤ) = cut (Int.ofNat ∘ w) C := by
  simp only [cutVal, Nat.cast_sum, cut]
  apply Finset.sum_congr rfl
  intro e _
  by_cases He : P e.1 ↔ P e.2 <;> simp [crosses, h, He]

private theorem cutVal_bound {n : ℕ} {w : Fin n × Fin n → ℕ}
    (hw : ∀ e, w e ≤ scaleN n) (hn : 0 < n) (P : Fin n → Prop) : cutVal w P ≤ (n+1)^11 :=
  sum_pair_bound fun e => by
    split
    · exact (hw e).trans (scale_bounds hn).2
    · exact Nat.zero_le _

private theorem ite_decidable_irrel {α : Type} {P : Prop} (d e : Decidable P) (a b : α) :
    @_root_.ite α P d a b = @_root_.ite α P e a b := by
  rw [Subsingleton.elim d e]

private theorem Num.cutValDef {k : ℕ} (hk : 63 ≤ k) {w : Weight Γ Δ}
    (hw : WeightDef k w) (hb : WeightOK w) {P : ModelPred (.vertex :: Γ) Δ} (hp : Definable P) :
    Num k (fun {n} G x r => cutVal (w G x r) (fun u => P G (u,x) r)) := by
  apply Num.sumPairs
  · intro Θ Ξ ρ σ u v
    apply (Num.ite ((hp.subst (vRen u ρ) σ).xor (hp.subst (vRen v ρ) σ)) (hw ρ σ u v)
      (Num.zero k)).congr
    intro n G x r
    simp only [pull_vRen]
    with_unfolding_all exact ite_decidable_irrel _ _ _ _
  · intro n G x r
    change Logic.cutVal (w G x r) (fun u => P G (u,x) r) < cap k n
    by_cases hn : 0 < n
    · exact (cutVal_bound (hb G x r) hn _).trans_lt (room hk hn (a := 11) (by decide))
    · have h : IsEmpty (Fin n × Fin n) := ⟨fun e => hn (npos e.1)⟩
      simp only [Logic.cutVal, Finset.univ_eq_empty, Finset.sum_empty]
      unfold cap
      positivity

private theorem Num.cardOf {k : ℕ} {P : ModelPred (.vertex :: Γ) Δ} (hp : Definable P) :
    Num k (fun {n} G x r => (Finset.univ.filter (fun v : Fin n => P G (v,x) r)).card) :=
  (Num.count k hp).congr (by
    intro n G x r
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_of_subtype _ (fun v => by simp))

private theorem Definable.numOdd {k : ℕ} {f : ModelNum Γ Δ} (hf : Num k f)
    (hB : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) x r, f G x r < cap k n - 1) :
    Definable (fun {n} G x r => Odd (f G x r)) := by
  let wk : Ren Γ (W k ++ Γ) := rightPos (W k)
  let d := Num.var (Γ := W k ++ Γ) (Δ := Δ) k leftPos
  let o := Num.one (Γ := W k ++ Γ) (Δ := Δ) k
  apply (Definable.existsN k (fun {n} G x r j => sat k n (sat k n (j+j) + sat k n 1) = f G x r)
    ((Definable.numEq ((d.add d).add o) (hf.subst wk (fun i => i))).congr (by
      intro n G x r
      simp only [wk, pull_id]))).congr
  intro n G x r
  have hh := hB G x r
  change (∃ j < cap k n, sat k n (sat k n (j+j) + sat k n 1) = f G x r) ↔
    ∃ j, f G x r = 2*j+1
  unfold sat
  constructor
  · rintro ⟨j,hj,h⟩
    exact ⟨j,by omega⟩
  · rintro ⟨j,hj⟩
    exact ⟨j,by omega,by omega⟩

private def levelFin {n : ℕ} (w : Fin n × Fin n → ℕ) (s t : Fin n) (j a : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun v => a < potentialState w s t j v)

private theorem levelFin_eq {n : ℕ} (w : Fin n × Fin n → ℕ) {s t : Fin n}
    (h : s ≠ t) (j a : ℕ) :
    levelFin w s t j a = levelSet (cutState (weightBound n) (Int.ofNat ∘ w) s t j) (a : ℤ) := by
  ext i
  simp only [levelFin, levelSet, Finset.mem_filter, Finset.mem_univ, true_and,
    ← cast_potentialState w h j i, Int.ofNat_lt]

private def levelCost {n : ℕ} (w : Fin n × Fin n → ℕ) (s t : Fin n) (j a : ℕ) : ℕ :=
  (n+1)*cutVal w (fun v => a < potentialState w s t j v) + (levelFin w s t j a).card

private theorem cast_levelCost {n : ℕ} (w : Fin n × Fin n → ℕ) {s t : Fin n}
    (h : s ≠ t) (j a : ℕ) :
    (levelCost w s t j a : ℤ) =
    cutCost (Int.ofNat ∘ w) (levelSet (cutState (weightBound n) (Int.ofNat ∘ w) s t j) (a : ℤ)) := by
  have hh := cast_cutVal w (fun v => a < potentialState w s t j v) (levelFin w s t j a)
    (fun v => by simp [levelFin])
  simp only [levelCost, Nat.cast_add, Nat.cast_mul, Nat.cast_one, hh, levelFin_eq w h j a]
  simp [cutCost]


private theorem Num.levelCostDef {k : ℕ} (hk : 63 ≤ k) {w : Weight Γ Δ}
    (hw : WeightDef k w) (hb : WeightOK w) (s t : Position .vertex Γ) (j a : Ren (W k) Γ) :
    Num k (fun {n} G x r => levelCost (w G x r) (vertexAt s x) (vertexAt t x)
      (wordAt (k := k) j x) (wordAt (k := k) a x)) := by
  let wk : Ren Γ (.vertex :: Γ) := Position.there
  let w' : Weight (.vertex :: Γ) Δ := fun {n} G x r => w G x.2 r
  have hw' : WeightDef k w' := by
    intro Θ Ξ ρ σ u v
    exact hw (fun i => ρ (Position.there i)) σ u v
  have hb' : WeightOK w' := fun G x r => hb G x.2 r
  have hp := Definable.numLt (Num.var (Δ := Δ) k (fun i => wk (a i)))
    (Num.cutPotential (w := w') hk hw' hb' (wk s) (wk t) .here (fun i => wk (j i)))
  have hp' : Definable (Γ := .vertex :: Γ) (Δ := Δ) (fun {n} G x r =>
      wordAt (k := k) a x.2 < potentialState (w G x.2 r) (vertexAt s x.2) (vertexAt t x.2)
        (wordAt (k := k) j x.2) x.1) := hp.congr (by intro n G x r; rfl)
  let P {n : ℕ} (G : SimpleGraph (Fin n)) (x : Assignment n Γ) (r : RelationAssignment n Δ) :=
    fun v => wordAt (k := k) a x < potentialState (w G x r) (vertexAt s x) (vertexAt t x)
      (wordAt (k := k) j x) v
  have hC := Num.cutValDef hk hw hb hp'
  have hS := Num.cardOf (k := k) hp'
  have h {n : ℕ} (x : Assignment n Γ) := npos (vertexAt s x)
  have hB (n : ℕ) (G : SimpleGraph (Fin n)) (x : Assignment n Γ) (r : RelationAssignment n Δ) :
      (n+1)*cutVal (w G x r) (P G x r) ≤ (n+1)^12 := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (cutVal_bound (hb G x r) (h x) _)
  have hn := (Num.baseN (Δ := Δ) hk s).mulExact hC (fun {n} G x r =>
    (hB n G x r).trans_lt (room hk (h x) (a := 12) (by decide)))
  have hadd := hn.addExact hS (fun {n} G x r => by
    apply add_room hk (h x) (a := 12) (by decide) (hB n G x r)
    apply le_trans (b := n)
    · exact (Finset.card_le_univ (α := Fin n) _).trans_eq (Fintype.card_fin n)
    · apply (Nat.le_succ n).trans
      simpa only [pow_one] using
        (base_pow_le (b := n+1) (a := 1) (c := 12) (by omega) (by decide)))
  apply hadd.congr
  intro n G x r
  unfold levelCost
  congr 1
  apply congrArg Finset.card
  ext v
  simp [levelFin]


private theorem Definable.existsTwoN {k : ℕ}
    (p : ∀ {n : ℕ}, SimpleGraph (Fin n) → Assignment n Γ → RelationAssignment n Δ → ℕ → ℕ → Prop)
    (hp : Definable (Γ := W k ++ (W k ++ Γ)) (fun {n} G x r =>
      p G (pull (Val := Value n) (rightPos (W k)) (pull (rightPos (W k)) x)) r
        (wordAt (k := k) (fun i => rightPos (W k) (leftPos i)) x) (wordAt (k := k) leftPos x))) :
    Definable (fun {n} G x r => ∃ j < cap k n, ∃ a < cap k n, p G x r j a) := by
  apply Definable.existsN k
  apply Definable.existsN k
  exact hp.congr (by intro n G x r; simp only [wordAt, pull_comp (Val := Value n) leftPos (rightPos (W k))])

private def candidateNat (n j a : ℕ) : Prop :=
  j ≤ cutRounds n (weightBound n) ∧ a < cutN n

private theorem Definable.candidateDef {k : ℕ} (hk : 63 ≤ k) (s : Position .vertex Γ)
    (j a : Ren (W k) Γ) :
    Definable (Δ := Δ) (fun {n} _ x _ => candidateNat n (wordAt (k := k) j x) (wordAt (k := k) a x)) :=
  (Definable.numLe (Num.var k j) (Num.rounds hk s)).and
    (Definable.numLt (Num.var k a) (Num.cutScaleN hk s))

private def bestNat (k : ℕ) {n : ℕ} (w : Fin n × Fin n → ℕ) (s t : Fin n) (j a : ℕ) : Prop :=
  candidateNat n j a ∧ ¬ ∃ l < cap k n, ∃ b < cap k n, candidateNat n l b ∧
    levelCost w s t l b < levelCost w s t j a

private theorem bestNat_iff {k n : ℕ} (hk : 63 ≤ k) (w : Fin n × Fin n → ℕ) {s t : Fin n}
    (h : s ≠ t) (j a : ℕ) :
    bestNat k w s t j a ↔ bestLevel (weightBound n) (Int.ofNat ∘ w) s t j (a : ℤ) := by
  have hcan (l b : ℕ) :
      candidateNat n l b ↔ candidate (weightBound n) (Int.ofNat ∘ w) s t l (b : ℤ) := by
    simp [candidateNat, candidate, Fintype.card_fin, ← cast_cutN, Int.ofNat_lt]
  unfold bestNat bestLevel
  rw [hcan]
  apply and_congr_right
  intro hc
  constructor
  · intro hn l b hb
    have hbb : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb.2.1
    have hb' : candidateNat n l b.toNat := (hcan ..).mpr (hbb ▸ hb)
    have hbl := hb'.1.trans_lt (cutRounds_room hk (npos s))
    have hba := hb'.2.trans ((cutN_bound (npos s)).trans_lt (room hk (npos s) (a := 28) (by decide)))
    have hh := not_lt.mp (fun hlt => hn ⟨l,hbl,b.toNat,hba,hb',hlt⟩)
    have hi := Int.ofNat_le.mpr hh
    rw [cast_levelCost w h, cast_levelCost w h, hbb] at hi
    exact hi
  · rintro hp ⟨l,hl,b,hb,hc',hlt⟩
    have hm := hp l (b : ℤ) ((hcan ..).mp hc')
    rw [← cast_levelCost w h, ← cast_levelCost w h] at hm
    exact (not_lt_of_ge (Int.ofNat_le.mp hm)) hlt

private theorem Definable.bestLevelDef {k : ℕ} (hk : 63 ≤ k) {w : Weight Γ Δ}
    (hw : WeightDef k w) (hb : WeightOK w) (s t : Position .vertex Γ) (j a : Ren (W k) Γ) :
    Definable (fun {n} G x r => bestNat k (w G x r) (vertexAt s x) (vertexAt t x)
      (wordAt (k := k) j x) (wordAt (k := k) a x)) := by
  let wk : Ren Γ (W k ++ (W k ++ Γ)) := fun i => rightPos (W k) (rightPos (W k) i)
  let l : Ren (W k) (W k ++ (W k ++ Γ)) := fun i => rightPos (W k) (leftPos i)
  let w' : Weight (W k ++ (W k ++ Γ)) Δ :=
    fun {n} G x r => w G (pull (Val := Value n) wk x) (pull (fun i => i) r)
  have hw' : WeightDef k w' := hw.subst wk (fun i => i)
  have hb' : WeightOK w' := fun G x r => hb G _ _
  have hx := (Definable.candidateDef (Δ := Δ) hk (wk s) l leftPos).and
    (Definable.numLt (Num.levelCostDef (w := w') hk hw' hb' (wk s) (wk t) l leftPos)
      (Num.levelCostDef (w := w') hk hw' hb' (wk s) (wk t) (fun i => wk (j i)) (fun i => wk (a i))))
  apply (Definable.candidateDef hk s j a).and
    (Definable.existsTwoN (k := k) (fun {n} G x r l b => candidateNat n l b ∧
      levelCost (w G x r) (vertexAt s x) (vertexAt t x) l b <
        levelCost (w G x r) (vertexAt s x) (vertexAt t x)
          (wordAt (k := k) j x) (wordAt (k := k) a x)) ?_).not
  apply hx.congr
  intro n G x r
  simp only [w', wk, l, wordAt, pull_comp, vertexAt, get_pull, pull_id]
  try rfl

private def decodedCut {n : ℕ} (w : Fin n × Fin n → ℕ) (s t : Fin n) : Finset (Fin n) :=
  if s = t then ∅ else cutSet (Int.ofNat ∘ w) (s,t)

/-- Minimizing capacity with cardinality as a tie breaker gives the
canonical cut recovered from the cut-potential iteration. -/
private theorem Definable.cutMember {k : ℕ} (hk : 63 ≤ k) {w : Weight Γ Δ}
    (hw : WeightDef k w) (hb : WeightOK w) (s t v : Position .vertex Γ) :
    Definable (fun {n} G x r => vertexAt v x ∈ decodedCut (w G x r) (vertexAt s x) (vertexAt t x)) := by
  let wk : Ren Γ (W k ++ (W k ++ Γ)) := fun i => rightPos (W k) (rightPos (W k) i)
  let j : Ren (W k) (W k ++ (W k ++ Γ)) := fun i => rightPos (W k) (leftPos i)
  let w' : Weight (W k ++ (W k ++ Γ)) Δ :=
    fun {n} G x r => w G (pull (Val := Value n) wk x) (pull (fun i => i) r)
  have hw' : WeightDef k w' := hw.subst wk (fun i => i)
  have hb' : WeightOK w' := fun G x r => hb G _ _
  have hx := (Definable.bestLevelDef (w := w') hk hw' hb' (wk s) (wk t) j leftPos).and
    (Definable.numLt (Num.var k leftPos) (Num.cutPotential (w := w') hk hw' hb' (wk s) (wk t) (wk v) j))
  apply ((Definable.eq (Δ := Δ) s t).not.and
    (Definable.existsTwoN (k := k) (fun {n} G x r j a => bestNat k (w G x r) (vertexAt s x) (vertexAt t x) j a ∧
      a < potentialState (w G x r) (vertexAt s x) (vertexAt t x) j (vertexAt v x))
      (hx.congr (by
        intro n G x r
        simp only [w', wk, j, wordAt, pull_comp, vertexAt, get_pull, pull_id]
        try rfl)))).congr
  intro n G x r
  let S := vertexAt s x
  let T := vertexAt t x
  let V := vertexAt v x
  let wt := w G x r
  change (S ≠ T ∧ ∃ j < cap k n, ∃ a < cap k n,
    bestNat k wt S T j a ∧ a < potentialState wt S T j V) ↔ V ∈ decodedCut wt S T
  by_cases he : S = T
  · simp [decodedCut, he]
  simp only [decodedCut, he, if_false, not_false_eq_true, true_and, cutSet, foundCut,
    Finset.mem_filter, Finset.mem_univ]
  rw [Fintype.card_fin]
  constructor
  · rintro ⟨_,j,_,a,_,hh,hv⟩
    exact ⟨j,(a : ℤ),(bestNat_iff hk wt he j a).mp hh,
      by rw [← cast_potentialState wt he j V]; exact Int.ofNat_lt.mpr hv⟩
  · rintro ⟨j,a,hh,hv⟩
    have ha : (a.toNat : ℤ) = a := Int.toNat_of_nonneg hh.1.2.1
    have hh' : bestNat k wt S T j a.toNat := (bestNat_iff hk wt he j _).mpr (ha ▸ hh)
    refine ⟨he,j,hh'.1.1.trans_lt (cutRounds_room hk (npos S)),a.toNat,
      hh'.1.2.trans ((cutN_bound (npos S)).trans_lt (room hk (npos S) (a := 28) (by decide))),
      hh',?_⟩
    apply Int.ofNat_lt.mp
    rwa [ha, cast_potentialState wt he]

private def degreeNat {n : ℕ} (w : Fin n × Fin n → ℕ) (v : Fin n) : ℕ :=
  ∑ e, if e.1 = v ∨ e.2 = v then w e else 0

private theorem cast_degreeNat {n : ℕ} (w : Fin n × Fin n → ℕ) (v : Fin n) :
    (degreeNat w v : ℤ) = degree (Int.ofNat ∘ w) v := by
  simp only [degreeNat, degree, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : e.1 = v ∨ e.2 = v <;> simp [incident, h]

private theorem Definable.largeDegree {k : ℕ} (hk : 63 ≤ k) {w : Weight Γ Δ}
    (hw : WeightDef k w) (hb : WeightOK w) (v : Position .vertex Γ) :
    Definable (fun {n} G x r => oversized (Int.ofNat ∘ w G x r) (vertexAt v x)) := by
  have hn {n : ℕ} (x : Assignment n Γ) := npos (vertexAt v x)
  have th := (Num.scale (Δ := Δ) hk v).addExact (Num.tol hk v) (fun {n} G x r =>
    add_room hk (hn x) (a := 9) (by decide)
      (scale_bounds (hn x)).2 ((scale_bounds (hn x)).1.trans (base_pow_le (by omega) (by decide))))
  have d : Num k (fun {n} G x r => degreeNat (w G x r) (vertexAt v x)) := by
    apply Num.sumPairs
    · intro Θ Ξ ρ σ u z
      apply (Num.ite ((Definable.eq (Δ := Ξ) u (ρ v)).or (Definable.eq z (ρ v)))
        (hw ρ σ u z) (Num.zero k)).congr
      intro n G x r
      simp only [vertexAt, get_pull]
      rfl
    · intro n G x r
      apply lt_of_le_of_lt _ (room hk (hn x) (a := 11) (by decide))
      apply sum_pair_bound
      intro e
      split
      · exact (hb G x r e).trans (scale_bounds (hn x)).2
      · exact Nat.zero_le _
  apply (Definable.numLt th d).congr
  intro n G x r
  change _ ↔ scale (Fintype.card (Fin n)) + tolerance (Fintype.card (Fin n)) <
    degree (Int.ofNat ∘ w G x r) (vertexAt v x)
  rw [← cast_degreeNat, Fintype.card_fin, ← cast_scaleN, ← cast_tolN, ← Nat.cast_add]
  exact Int.ofNat_lt.symm

private theorem Definable.smallCut {k : ℕ} (hk : 63 ≤ k) {w : Weight Γ Δ}
    (hw : WeightDef k w) (hb : WeightOK w) (s t : Position .vertex Γ) :
    Definable (fun {n} G x r => undersized (Int.ofNat ∘ w G x r) (vertexAt s x,vertexAt t x)) := by
  let wk : Ren Γ (.vertex :: Γ) := Position.there
  let w' : Weight (.vertex :: Γ) Δ := fun {n} G x r => w G x.2 r
  have hW' : WeightDef k w' := by
    intro Θ Ξ ρ σ u v
    exact hw (fun i => ρ (Position.there i)) σ u v
  have hB' : WeightOK w' := fun G x r => hb G x.2 r
  have hP := Definable.cutMember (w := w') hk hW' hB'  (wk s) (wk t) .here
  let P {n : ℕ} (G : SimpleGraph (Fin n)) (x : Assignment n Γ) (r : RelationAssignment n Δ) :=
    fun v => v ∈ decodedCut (w G x r) (vertexAt s x) (vertexAt t x)
  have hCard : Num k (fun {n} G x r => (Finset.univ.filter (P G x r)).card) :=
    (Num.cardOf (k := k) hP).congr (by
      intro n G x r
      apply congrArg Finset.card
      ext v
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
      rfl)
  have ho := Definable.numOdd hCard (fun {n} G x r => by
    change (Finset.univ.filter (P G x r)).card < cap k n - 1
    have hc : (Finset.univ.filter (P G x r)).card ≤ n := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.filter (P G x r))
    have hr := room hk (npos (vertexAt s x)) (a := 1) (by decide)
    simp only [pow_one] at hr
    omega)
  have hC : Num k (fun {n} G x r => cutVal (w G x r) (P G x r)) :=
    (Num.cutValDef hk hw hb hP).congr (by intro n G x r; rfl)
  have hlt := Definable.numLt hC ((Num.scale (Δ := Δ) hk s).sub (Num.tol hk s))
  apply (((Definable.eq (Δ := Δ) s t).not.and ho).and hlt).congr
  intro n G x r
  let S := vertexAt s x
  let T := vertexAt t x
  let ww := w G x r
  let C := cutSet (Int.ofNat ∘ ww) (S,T)
  change ((S ≠ T ∧ Odd (Finset.univ.filter (P G x r)).card) ∧
    cutVal ww (P G x r) < scaleN n - tolN n) ↔
      S ≠ T ∧ Odd C.card ∧ cut (Int.ofNat ∘ ww) C <
        scale (Fintype.card (Fin n)) - tolerance (Fintype.card (Fin n))
  by_cases h : S = T
  · simp [h]
  have hc : Finset.univ.filter (P G x r) = C := by
    ext v
    simp [P, decodedCut, S, T, C, ww, h]
  have htol : tolN n ≤ scaleN n :=
    le_mul_of_one_le_left (Nat.zero_le _) (by omega)
  have hc' := cast_cutVal ww (P G x r) C (fun v => by
    simp [P, decodedCut, S, T, C, ww, h])
  have hlt' : cutVal ww (P G x r) < scaleN n - tolN n ↔
      cut (Int.ofNat ∘ ww) C < scale n - tolerance n := by
    rw [← hc', ← cast_scaleN, ← cast_tolN, ← Nat.cast_sub htol]
    exact Int.ofNat_lt.symm
  rw [hc, Fintype.card_fin, hlt']
  tauto

private def countUp {n : ℕ} (w : Fin n × Fin n → ℕ) (e : Fin n × Fin n) : ℕ :=
  ∑ v : Fin n, if oversized (Int.ofNat ∘ w) v ∧ (e.1 = v ∨ e.2 = v) then 1 else 0

private def countDown {n : ℕ} (w : Fin n × Fin n → ℕ) (e : Fin n × Fin n) : ℕ :=
  ∑ d : Fin n × Fin n, if undersized (Int.ofNat ∘ w) d ∧
    ¬ (e.1 ∈ decodedCut w d.1 d.2 ↔ e.2 ∈ decodedCut w d.1 d.2) then 1 else 0

private theorem countDown_bound {n : ℕ} (w : Fin n × Fin n → ℕ) (e : Fin n × Fin n) :
    countDown w e ≤ (n+1)^2 :=
  sum_pair_bound (a := 0) (fun d => by split <;> simp)

private theorem Num.countUp {k : ℕ} (hk : 63 ≤ k) {w : Weight Γ Δ}
    (hw : WeightDef k w) (hb : WeightOK w) (u v : Position .vertex Γ) :
    Num k (fun {n} G x r => countUp (w G x r) (vertexAt u x,vertexAt v x)) := by
  let wk : Ren Γ (.vertex :: Γ) := Position.there
  let w' : Weight (.vertex :: Γ) Δ := fun {n} G x r => w G x.2 r
  have hW' : WeightDef k w' := by
    intro Θ Ξ ρ σ i j
    exact hw (fun i => ρ (Position.there i)) σ i j
  have hB' : WeightOK w' := fun G x r => hb G x.2 r
  have hp := (Definable.largeDegree (w := w') hk hW' hB' .here).and
    ((Definable.eq (Δ := Δ) (wk u) .here).or (Definable.eq (wk v) .here))
  apply (Num.cardOf (k := k) hp).congr
  intro n G x r
  simp only [Logic.countUp, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  simp only [Nat.cast_id]
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rfl


private theorem Num.countDown {k : ℕ} (hk : 63 ≤ k) {w : Weight Γ Δ}
    (hw : WeightDef k w) (hb : WeightOK w) (u v : Position .vertex Γ) :
    Num k (fun {n} G x r => countDown (w G x r) (vertexAt u x,vertexAt v x)) := by
  apply Num.sumPairs
  · intro Θ Ξ ρ σ s t
    let w' : Weight Θ Ξ := fun {n} G x r => w G (pull (Val := Value n) ρ x) (pull σ r)
    have hW : WeightDef k w' := hw.subst ρ σ
    have hB : WeightOK w' := fun G x r => hb G _ _
    have H := Definable.smallCut (w := w') hk hW hB s t
    have HU := Definable.cutMember (w := w') hk hW hB s t (ρ u)
    have HV := Definable.cutMember (w := w') hk hW hB s t (ρ v)
    apply (Num.ite (H.and (HU.xor HV)) (Num.oneExact hk s) (Num.zero k)).congr
    intro n G x r
    simp only [w', vertexAt_pull]
    split_ifs <;> first | rfl | contradiction
  · intro n G x r
    exact (countDown_bound ..).trans_lt (room hk (npos (vertexAt u x)) (a := 2) (by decide))

private theorem cast_countGrad {n : ℕ} (w : Fin n × Fin n → ℕ) (e : Fin n × Fin n) :
    (countUp w e : ℤ) - (countDown w e : ℤ) = gradient (Int.ofNat ∘ w) e := by
  simp only [gradient, bad, Finset.sum_filter, Fintype.sum_sum_type, coefficient, Sum.elim_inl,
    Sum.elim_inr, countUp, countDown, Nat.cast_sum]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro v _
    by_cases h : oversized (Int.ofNat ∘ w) v <;> by_cases he : e.1 = v ∨ e.2 = v <;>
      simp [incident, h, he]
  · apply Finset.sum_congr rfl
    intro d _
    by_cases h : undersized (Int.ofNat ∘ w) d
    · have hne := h.1
      by_cases he : e.1 ∈ cutSet (Int.ofNat ∘ w) d ↔ e.2 ∈ cutSet (Int.ofNat ∘ w) d <;>
        simp [h, decodedCut, hne, Prod.mk.eta, crosses, he]
    · simp [h]

private def matchingNext {n : ℕ} (G : SimpleGraph (Fin n)) (w : Fin n × Fin n → ℕ) (e : Fin n × Fin n) :=
  if G.Adj e.1 e.2 then min (scaleN n) (w e + countDown w e - countUp w e) else 0

private theorem Num.matchingNextDef {k : ℕ} (hk : 63 ≤ k) {w : Weight Γ Δ}
    (hw : WeightDef k w) (hb : WeightOK w) (u v : Position .vertex Γ) :
    Num k (fun {n} G x r => matchingNext G (w G x r) (vertexAt u x,vertexAt v x)) := by
  have h := (hw.applyAt u v).addExact (Num.countDown hk hw hb u v) (fun {n} G x r =>
    add_room hk (npos (vertexAt u x)) (a := 9) (by decide)
      ((hb G x r _).trans (scale_bounds (npos (vertexAt u x))).2)
      ((countDown_bound ..).trans (base_pow_le (by omega) (by decide))))
  apply (Num.ite (Definable.edge u v) ((Num.scale hk u).min (h.sub (Num.countUp hk hw hb u v)))
    (Num.zero k)).congr
  intro n G x r
  rfl

private theorem cast_matchingNext {n : ℕ} (G : SimpleGraph (Fin n)) (w : Fin n × Fin n → ℕ) (e : Fin n × Fin n) :
    (matchingNext G w e : ℤ) = matchingStep G (Int.ofNat ∘ w) e := by
  unfold matchingNext matchingStep
  rw [← cast_countGrad, Fintype.card_fin, ← cast_scaleN]
  by_cases h : G.Adj e.1 e.2
  · simp only [h, if_true, Nat.cast_min, Function.comp_apply, clip]
    have hh : Int.ofNat (w e) = (w e : ℤ) := rfl
    rw [hh]
    by_cases hl : countUp w e ≤ w e + countDown w e
    · rw [Nat.cast_sub hl, Nat.cast_add]
      omega
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hl)]
      have hs : 0 ≤ (scaleN n : ℤ) := Int.natCast_nonneg _
      omega
  · simp [h, clip]

private def matchNat {n : ℕ} (G : SimpleGraph (Fin n)) (j : ℕ) (e : Fin n × Fin n) : ℕ :=
  (matchingState G j e).toNat

private theorem matchNat_bound {n : ℕ} (G : SimpleGraph (Fin n)) (j : ℕ) (e : Fin n × Fin n) :
    matchNat G j e ≤ scaleN n := by
  have h := (matchingState_valid G j e).2
  rw [Fintype.card_fin, ← cast_scaleN] at h
  have hh : matchingState G j e ≤ (scaleN n : ℤ) := h.trans (by
    split
    · exact le_rfl
    · exact Int.natCast_nonneg _)
  simpa only [matchNat, Int.toNat_natCast] using Int.toNat_le_toNat hh

private theorem cast_matchNat {n : ℕ} (G : SimpleGraph (Fin n)) (j : ℕ) :
    Int.ofNat ∘ matchNat G j = matchingState G j :=
  funext fun e => Int.toNat_of_nonneg (matchingState_valid G j e).1

private theorem matchingNext_state {n : ℕ} (G : SimpleGraph (Fin n)) (j : ℕ) (e : Fin n × Fin n) :
    matchingNext G (matchNat G j) e = matchNat G (j+1) e := by
  apply Int.ofNat_inj.mp
  rw [cast_matchingNext, cast_matchNat]
  change matchingStep G (matchingState G j) e = (Int.ofNat ∘ matchNat G (j+1)) e
  rw [cast_matchNat]
  exact (congrFun (Function.iterate_succ_apply' (matchingStep G) j (fun _ => 0)) e).symm

private def tableWeight {k n : ℕ} (R : Set (Assignment n (Table k [.vertex,.vertex])))
    (q : Assignment n (W k)) (e : Fin n × Fin n) : ℕ :=
  min (scaleN n) (tableRead R q (e.1,e.2,()))

private theorem WeightDef.tableWeight {k : ℕ} (hk : 63 ≤ k)
    (R : Position (Table k [.vertex,.vertex]) Δ) (j : Ren (W k) Γ) :
    WeightDef k (fun {n} _ x r => tableWeight (Tuple.get R r) (pull (Val := Value n) j x)) := by
  intro Θ Ξ ρ σ u v
  apply ((Num.scale (Δ := Ξ) hk u).min
    (Num.read (σ R) (fun i => ρ (j i)) (pairV u v))).congr
  intro n G x r
  simp only [Logic.tableWeight, pull_comp (Val := Value n) j ρ, get_pull, pull_pairV]
  try rfl

/-- The matching iteration reads the previous edge weights from its relation.
Its update uses the cut-potential iteration with those weights as parameters. -/
private theorem Num.matchingState {k : ℕ} (hk : 63 ≤ k)
    (j : Ren (W k) Γ) (u v : Position .vertex Γ) :
    Num (Δ := Δ) k (fun {n} G x _ => matchNat G (wordAt (k := k) j x) (vertexAt u x,vertexAt v x)) := by
  let F := fun {n : ℕ} (G : SimpleGraph (Fin n)) (_ : Assignment n Γ) (_ : RelationAssignment n Δ)
    (j : ℕ) (a : Assignment n [.vertex,.vertex]) => matchNat G j (a.1,a.2.1)
  let U := fun {n : ℕ} (G : SimpleGraph (Fin n)) (_ : Assignment n Γ) (_ : RelationAssignment n Δ)
    (R : Set (Assignment n (Table k [.vertex,.vertex]))) (q : Assignment n (W k)) (a : Assignment n [.vertex,.vertex]) =>
      matchingNext G (tableWeight R q) (a.1,a.2.1)
  have hB : ∀ {n} (G : SimpleGraph (Fin n)) x r j a, F G x r j a < cap k n := by
    intro n G x r j a
    exact (matchNat_bound ..).trans_lt
      ((scale_bounds (npos a.1)).2.trans_lt (room hk (npos a.1) (a := 9) (by decide)))
  apply (Num.table j (pairV u v) F U hB ?_ ?_ ?_).congr
  · intro n G x r
    simp only [pull_pairV, F]
  · intro n G x r l q a hq
    have hh : tableWeight (tablePrefix (F G x r) l) q = matchNat G (word (k+1) q) := by
      funext e
      unfold tableWeight
      rw [tableRead_prefix (A := [.vertex,.vertex]) q (e.1,e.2,()) hq (hB G x r _ _)]
      exact min_eq_right (matchNat_bound ..)
    simp only [U, F, hh, matchingNext_state]
  · intro Θ Ξ ρ σ a z
    exact Definable.wordZero (k+1) z
  · intro Θ Ξ ρ σ R q a z
    let u := a Position.here
    let v := a (Position.there Position.here)
    let w : Weight Θ Ξ := fun {n} _ x r => tableWeight (Tuple.get R r) (pull (Val := Value n) q x)
    have hw : WeightDef k w := WeightDef.tableWeight hk R q
    have hb : WeightOK w := fun G x r e => min_le_left ..
    apply ((Num.matchingNextDef (w := w) hk hw hb u v).atWord (fun i => i) (fun i => i) z).congr
    intro n G x r
    simp only [pull_id, U]
    rfl

private theorem Definable.accepted {k : ℕ} (hk : 63 ≤ k) {w : Weight Γ Δ}
    (hw : WeightDef k w) (hb : WeightOK w) :
    Definable (fun {n} G x r => accepted (Int.ofNat ∘ w G x r)) := by
  let w' : Weight (.vertex :: Γ) Δ := fun {n} G x r => w G x.2 r
  let w'' : Weight (.vertex :: .vertex :: Γ) Δ := fun {n} G x r => w G x.2.2 r
  have hW' : WeightDef k w' := by
    intro Θ Ξ ρ σ i j
    exact hw (fun i => ρ (Position.there i)) σ i j
  have hW'' : WeightDef k w'' := by
    intro Θ Ξ ρ σ i j
    exact hw (fun i => ρ (Position.there (Position.there i))) σ i j
  have hB' : WeightOK w' := fun G x r => hb G x.2 r
  have hB'' : WeightOK w'' := fun G x r => hb G x.2.2 r
  have ho := (Definable.largeDegree (w := w') hk hW' hB' .here).not.forallV
  have hu := (Definable.smallCut (w := w'') hk hW'' hB'' (.there .here) .here).not.forallV.forallV
  exact (ho.and hu).congr (by
    intro n G x r
    constructor
    · rintro ⟨hl,hr⟩
      exact ⟨hl, fun e => hr e.1 e.2⟩
    · rintro ⟨hl,hr⟩
      exact ⟨hl, fun u v => hr (u,v)⟩)

private theorem accepted_stage_definable_aux {k : ℕ} (hk : 63 ≤ k) :
    Definable (Γ := W k) (Δ := []) (fun {n} G t _ =>
      0 < n ∧ accepted (matchingState G (word (k+1) t))) := by
  let w : Weight (W k) [] := fun {n} G t _ => matchNat G (word (k+1) t)
  have hw : WeightDef k w := by
    intro Θ Ξ ρ σ u v
    exact Num.matchingState (Δ := Ξ) hk ρ u v
  have hb : WeightOK w := fun G x r e => matchNat_bound G _ e
  apply (Definable.emptyGraph.not.and (Definable.accepted hk hw hb)).congr
  intro n G x r
  simp only [w, cast_matchNat, Nat.pos_iff_ne_zero]

private theorem matching_predicate_definable (k : ℕ)
    (bounds : ∀ n : ℕ, 0 < n → matchingRounds n < (n+1)^k)
    (stages : Definable (Γ := numberCtx k) (Δ := []) (fun {n} G t _ =>
      0 < n ∧ accepted (matchingState G (word k t)))) :
    Definable (Γ := []) (Δ := []) (fun {n} G _ _ =>
      ∃ M : G.Subgraph, M.IsPerfectMatching) := by
  apply (Definable.emptyGraph.or ((Definable.evenSize (Γ := []) (Δ := [])).and
    (Definable.existsTuple (Γ := []) (A := numberCtx k)
      (stages.subst leftPos (fun i => i))))).congr
  intro n G x r
  have happ (a : Assignment n (numberCtx k)) :
      pull (Val := Value n) leftPos (Tuple.append (numberCtx k) a x) = a :=
    pull_leftPos a x
  constructor
  · intro h
    rcases h with hn | ⟨he, a, hn, ha⟩
    · subst n
      exact ⟨⊥, SimpleGraph.Subgraph.isPerfectMatching_iff.mpr (fun x => Fin.elim0 x)⟩
    · have hN : Even (Fintype.card (Fin n)) := by simpa using he
      exact accepted_has_matching G (matchingState_valid G _) hN ha
  · intro h
    by_cases hn : n = 0
    · exact Or.inl hn
    · have hn' : 0 < n := by omega
      obtain ⟨he, j, hj, ha⟩ := (matching_decision G).mpr h
      have hj' : j < (n+1)^k :=
        (show j ≤ matchingRounds n by simpa only [Fintype.card_fin] using hj).trans_lt (bounds n hn')
      obtain ⟨t, ht⟩ := word_surj hj'
      exact Or.inr ⟨by simpa using he, t, hn', by rwa [happ, ht]⟩

theorem matching_formula :
    ∃ φ : Formula [] [], ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
      Holds G φ () () ↔ ∃ M : G.Subgraph, M.IsPerfectMatching := by
  obtain ⟨φ, hφ⟩ := matching_predicate_definable 64
    matchingRounds_bounded (accepted_stage_definable_aux (k := 63) (by decide))
  exact ⟨φ, fun _ G => hφ G () ()⟩

end Logic

end

end OMA.MatchingFPC

theorem OMA.solution : type_of% @OMA.S_opg_fixed_point_logic_with_counting.main :=
  OMA.MatchingFPC.Logic.matching_formula
