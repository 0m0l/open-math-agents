import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1
import Mathlib

/-! A finite quadratic test for the half-mass bound on the explicit 16-vertex graph. -/

open scoped BigOperators

noncomputable section

namespace OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H1_R2

private abbrev V := Fin 8 ⊕ Fin 8

private def adj : V → V → Prop := fun x y =>
  match x, y with
  | Sum.inl p, Sum.inl q =>
      3 ≤ (q.val + 8 - p.val) % 8 ∧ (q.val + 8 - p.val) % 8 ≤ 5
  | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
      ((t.val = 0 ∨ t.val = 3) ∧ p.val < 3) ∨
      ((t.val = 4 ∨ t.val = 1) ∧ 3 ≤ p.val ∧ p.val < 6) ∨
      ((t.val = 2 ∨ t.val = 5) ∧ 6 ≤ p.val)
  | Sum.inr t₁, Sum.inr t₂ =>
      (t₁.val < 6 ∧ t₂.val < 6 ∧
        ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
      (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
      (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
      (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
      (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))

private theorem loopless (x : V) : ¬ adj x x := by
  rcases x with x | x <;> fin_cases x <;> unfold adj <;> decide

private def energy (s : V → ℝ) : ℝ := by
  classical
  exact ∑ x, ∑ y, if adj x y then s x * s y else 0

private theorem same_ite (p : Prop) (d e : Decidable p) (a b : ℝ) :
    @ite ℝ p d a b = @ite ℝ p e a b :=
  congrArg (fun k : Decidable p => @ite ℝ p k a b) (Subsingleton.elim d e)

private def mass (w : V → ℝ) (T : Finset V) : ℝ :=
  ∑ z ∈ T, w z

private def independent (I : Finset V) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, ¬ adj x y

private def maximalIndependent : Finset (Finset V) := by
  classical
  exact (Finset.univ : Finset V).powerset.filter
    (fun I => independent I ∧ ∀ v : V, v ∉ I → ¬ independent (insert v I))

private theorem mem_maximalIndependent (I : Finset V) :
    I ∈ maximalIndependent ↔
      independent I ∧ ∀ v : V, v ∉ I → ¬ independent (insert v I) := by
  classical
  simp [maximalIndependent]

private theorem independent_tests {w : V → ℝ} (hw : ∀ z, 0 ≤ w z) :
    (∀ I : Finset V, independent I → mass w I < 2 / 5) ↔
    (∀ I ∈ maximalIndependent, mass w I < 2 / 5) := by
  classical
  constructor
  · intro h I hI
    exact h I ((mem_maximalIndependent I).mp hI).1
  · intro h I hI
    let C := (Finset.univ : Finset V).powerset.filter
      (fun J => independent J ∧ I ⊆ J)
    have hmem (J : Finset V) : J ∈ C ↔ independent J ∧ I ⊆ J := by
      simp [C]
    have hIC : I ∈ C := (hmem I).mpr ⟨hI, by simp⟩
    obtain ⟨J, hJC, hmax⟩ :=
      Finset.exists_max_image C (fun K : Finset V => K.card) ⟨I, hIC⟩
    obtain ⟨hJ, hIJ⟩ := (hmem J).mp hJC
    have hJmax : J ∈ maximalIndependent := by
      apply (mem_maximalIndependent J).mpr
      refine ⟨hJ, ?_⟩
      intro v hv hins
      have hsub : J ⊆ insert v J := by
        intro z hz
        exact Finset.mem_insert_of_mem hz
      have hC : insert v J ∈ C := (hmem _).mpr ⟨hins, hIJ.trans hsub⟩
      have he : J = insert v J :=
        Finset.eq_of_subset_of_card_le hsub (hmax _ hC)
      apply hv
      rw [he]
      exact Finset.mem_insert_self v J
    have hle : mass w I ≤ mass w J :=
      Finset.sum_le_sum_of_subset_of_nonneg hIJ (fun z _ _ => hw z)
    exact lt_of_le_of_lt hle (h J hJmax)

private def fractional (w s : V → ℝ) : Finset V := by
  classical
  exact Finset.univ.filter (fun z => 0 < s z ∧ s z < w z)

private theorem mem_fractional {w s : V → ℝ} {z : V} :
    z ∈ fractional w s ↔ 0 < s z ∧ s z < w z := by
  classical
  simp [fractional]

private def direction (i j z : V) : ℝ :=
  (if z = i then 1 else 0) - (if z = j then 1 else 0)

private def room (w s : V → ℝ) (i j : V) : ℝ :=
  min (w i - s i) (s j)

private def moved (w s : V → ℝ) (i j : V) (z : V) : ℝ :=
  s z + room w s i j * direction i j z

private theorem direction_edge {i j x y : V} (hij : i ≠ j) (hxy : adj x y) :
    direction i j x * direction i j y ≤ 0 := by
  have hne : x ≠ y := by
    intro he
    subst y
    exact loopless x hxy
  by_cases hxi : x = i
  · subst x
    by_cases hyj : y = j
    · subst y
      norm_num [direction, hij, Ne.symm hij]
    · simp [direction, hij, Ne.symm hne, hyj]
  · by_cases hxj : x = j
    · subst x
      by_cases hyi : y = i
      · subst y
        norm_num [direction, hij, Ne.symm hij]
      · simp [direction, hxi, hyi, Ne.symm hne]
    · simp [direction, hxi, hxj]

private theorem transfer_energy (s d : V → ℝ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : ∀ x y, adj x y → d x * d y ≤ 0) :
    b * energy (fun z => s z + a * d z) +
      a * energy (fun z => s z - b * d z) ≤ (a + b) * energy s := by
  classical
  simp only [energy, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => ?_))
  by_cases h : adj x y
  · simp only [if_pos h]
    have hc : (a * b * (a + b)) * (d x * d y) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (mul_nonneg ha hb) (add_nonneg ha hb)) (hd x y h)
    calc
      _ = (a + b) * (s x * s y) + (a * b * (a + b)) * (d x * d y) := by
        ring
      _ ≤ _ := add_le_of_nonpos_right hc
  · simp [h]

private theorem moved_spec (w s : V → ℝ) (i j : V) (hij : i ≠ j)
    (hs : ∀ z, 0 ≤ s z ∧ s z ≤ w z)
    (hi : i ∈ fractional w s) (hj : j ∈ fractional w s) :
    (∀ z, 0 ≤ moved w s i j z ∧ moved w s i j z ≤ w z) ∧
      (∑ z, moved w s i j z) = (∑ z, s z) ∧
      (fractional w (moved w s i j)).card < (fractional w s).card := by
  classical
  let t := room w s i j
  let u := moved w s i j
  change (∀ z, 0 ≤ u z ∧ u z ≤ w z) ∧
    (∑ z, u z) = (∑ z, s z) ∧ (fractional w u).card < (fractional w s).card
  have ht : 0 ≤ t :=
    le_min (sub_nonneg.mpr (mem_fractional.mp hi).2.le) (hs j).1
  have hti : t ≤ w i - s i := min_le_left _ _
  have htj : t ≤ s j := min_le_right _ _
  have hui : u i = s i + t := by simp [u, moved, t, direction, hij]
  have huj : u j = s j - t := by
    simp [u, moved, t, direction, Ne.symm hij, sub_eq_add_neg]
  have huo (z : V) (hzi : z ≠ i) (hzj : z ≠ j) : u z = s z := by
    simp [u, moved, direction, hzi, hzj]
  have hdir : (∑ z : V, direction i j z) = 0 := by
    simp [direction, Finset.sum_sub_distrib]
  have hm : (∑ z, u z) = (∑ z, s z) := by
    change (∑ z : V, (s z + t * direction i j z)) = _
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hdir, mul_zero, add_zero]
  have hsub : fractional w u ⊆ fractional w s := by
    intro z hz
    by_cases hzi : z = i
    · simpa only [hzi] using hi
    · by_cases hzj : z = j
      · simpa only [hzj] using hj
      · exact mem_fractional.mpr (by
          simpa only [huo z hzi hzj] using (mem_fractional.mp hz))
  refine ⟨?_, hm, ?_⟩
  · intro z
    by_cases hzi : z = i
    · subst z
      rw [hui]
      constructor <;> linarith only [(hs i).1, ht, hti]
    · by_cases hzj : z = j
      · subst z
        rw [huj]
        constructor <;> linarith only [(hs j).2, ht, htj]
      · rw [huo z hzi hzj]
        exact hs z
  · apply lt_of_not_ge
    intro hcard
    have he := Finset.eq_of_subset_of_card_le hsub hcard
    rcases le_total (w i - s i) (s j) with hmin | hmin
    · have hti' : t = w i - s i := min_eq_left hmin
      have heq : u i = w i := by
        rw [hui, hti']
        ring
      have hiu : i ∈ fractional w u := by rwa [he]
      exact (mem_fractional.mp hiu).2.ne heq
    · have htj' : t = s j := min_eq_right hmin
      have heq : u j = 0 := by rw [huj, htj', sub_self]
      have hju : j ∈ fractional w u := by rwa [he]
      exact (mem_fractional.mp hju).1.ne heq.symm

private theorem round_to_one (w s : V → ℝ) (hs : ∀ z, 0 ≤ s z ∧ s z ≤ w z) :
    ∃ u : V → ℝ, (∀ z, 0 ≤ u z ∧ u z ≤ w z) ∧
      (∑ z, u z) = (∑ z, s z) ∧ energy u ≤ energy s ∧
      (fractional w u).card ≤ 1 := by
  classical
  have go : ∀ n : ℕ, ∀ s : V → ℝ, (fractional w s).card = n →
      (∀ z, 0 ≤ s z ∧ s z ≤ w z) →
      ∃ u : V → ℝ, (∀ z, 0 ≤ u z ∧ u z ≤ w z) ∧
        (∑ z, u z) = (∑ z, s z) ∧ energy u ≤ energy s ∧
        (fractional w u).card ≤ 1 := by
    intro n
    refine Nat.strongRecOn n ?_
    intro k ih s hk hbounds
    by_cases hsmall : (fractional w s).card ≤ 1
    · exact ⟨s, hbounds, rfl, le_rfl, hsmall⟩
    have hlarge : 1 < (fractional w s).card := lt_of_not_ge hsmall
    obtain ⟨i, hi⟩ := Finset.card_pos.mp
      (show 0 < (fractional w s).card by omega)
    obtain ⟨j, hj'⟩ := Finset.card_pos.mp
      (show 0 < ((fractional w s).erase i).card by
        rw [Finset.card_erase_of_mem hi]
        omega)
    obtain ⟨hji, hj⟩ := Finset.mem_erase.mp hj'
    have hij : i ≠ j := Ne.symm hji
    let a := room w s i j
    let b := room w s j i
    have ha : 0 < a :=
      lt_min (sub_pos.mpr (mem_fractional.mp hi).2) (mem_fractional.mp hj).1
    have hb : 0 < b :=
      lt_min (sub_pos.mpr (mem_fractional.mp hj).2) (mem_fractional.mp hi).1
    have hswap (z : V) : direction j i z = -direction i j z := by
      unfold direction
      ring
    have hforward : moved w s i j = (fun z => s z + a * direction i j z) := rfl
    have hbackward : moved w s j i = (fun z => s z - b * direction i j z) := by
      funext z
      change s z + b * direction j i z = s z - b * direction i j z
      simp only [hswap, mul_neg, sub_eq_add_neg]
    have hq : b * energy (moved w s i j) + a * energy (moved w s j i) ≤
        (a + b) * energy s := by
      rw [hforward, hbackward]
      exact transfer_energy s (direction i j) a b ha.le hb.le
        (fun _ _ hxy => direction_edge hij hxy)
    have hend : energy (moved w s i j) ≤ energy s ∨
        energy (moved w s j i) ≤ energy s := by
      by_contra! h
      have hlt := add_lt_add (mul_lt_mul_of_pos_left h.1 hb)
        (mul_lt_mul_of_pos_left h.2 ha)
      rw [← add_mul, add_comm b a] at hlt
      exact (not_lt_of_ge hq) hlt
    have hstep : ∃ u : V → ℝ, (∀ z, 0 ≤ u z ∧ u z ≤ w z) ∧
        (∑ z, u z) = (∑ z, s z) ∧ energy u ≤ energy s ∧
        (fractional w u).card < k := by
      rcases hend with h | h
      · obtain ⟨hu, hm, hc⟩ := moved_spec w s i j hij hbounds hi hj
        exact ⟨moved w s i j, hu, hm, h, by simpa only [hk] using hc⟩
      · obtain ⟨hu, hm, hc⟩ := moved_spec w s j i hji hbounds hj hi
        exact ⟨moved w s j i, hu, hm, h, by simpa only [hk] using hc⟩
    obtain ⟨u, hu, hm, hq', hc⟩ := hstep
    obtain ⟨v, hv, hm', hq'', hc'⟩ := ih _ hc u rfl hu
    exact ⟨v, hv, hm'.trans hm, hq''.trans hq', hc'⟩
  exact go _ s rfl hs

private def atCapacity (w : V → ℝ) (T : Finset V) (v : V) (r : ℝ)
    (z : V) : ℝ :=
  if z ∈ T then w z else if z = v then r else 0

private def fill (w : V → ℝ) (T : Finset V) (v : V) : V → ℝ :=
  atCapacity w T v (1 / 2 - mass w T)

private def usable (w : V → ℝ) (T : Finset V) (v : V) : Prop :=
  v ∉ T ∧ mass w T ≤ 1 / 2 ∧ 1 / 2 ≤ mass w T + w v

private theorem atCapacity_sum (w : V → ℝ) (T : Finset V) (v : V) (r : ℝ)
    (hv : v ∉ T) :
    (∑ z, atCapacity w T v r z) = mass w T + r := by
  classical
  have h (z : V) : atCapacity w T v r z =
      (if z ∈ T then w z else 0) + (if z = v then r else 0) := by
    by_cases hz : z ∈ T
    · have hne : z ≠ v := by
        intro he
        subst z
        exact hv hz
      simp [atCapacity, hz, hne]
    · simp [atCapacity, hz]
  have hleft : (∑ z : V, if z ∈ T then w z else 0) = mass w T := by
    have he : (Finset.univ : Finset V).filter (fun z => z ∈ T) = T := by
      ext z
      simp
    unfold mass
    rw [← Finset.sum_filter, he]
  simp [h, Finset.sum_add_distrib, hleft]

private theorem fill_spec {w : V → ℝ} (hw : ∀ z, 0 ≤ w z)
    {T : Finset V} {v : V} (h : usable w T v) :
    (∀ z, 0 ≤ fill w T v z ∧ fill w T v z ≤ w z) ∧
      (∑ z, fill w T v z) = 1 / 2 := by
  classical
  obtain ⟨hv, hlo, hhi⟩ := h
  constructor
  · intro z
    by_cases hz : z ∈ T
    · simp [fill, atCapacity, hz, hw z]
    · by_cases hzv : z = v
      · subst z
        have hr : 0 ≤ 1 / 2 - mass w T ∧ 1 / 2 - mass w T ≤ w v :=
          ⟨by linarith only [hlo], by linarith only [hhi]⟩
        simpa [fill, atCapacity, hv] using hr
      · simp [fill, atCapacity, hz, hzv, hw z]
  · unfold fill
    rw [atCapacity_sum _ _ _ _ hv]
    ring

private theorem sparse_fill {w u : V → ℝ} (hn : (∑ z, w z) = 1)
    (hu : ∀ z, 0 ≤ u z ∧ u z ≤ w z) (hm : (∑ z, u z) = 1 / 2)
    (hc : (fractional w u).card ≤ 1) :
    ∃ (T : Finset V) (v : V), usable w T v ∧ fill w T v = u := by
  classical
  let T := (Finset.univ : Finset V).filter (fun z => u z = w z)
  have hT (z : V) : z ∈ T ↔ u z = w z := by simp [T]
  have hex : ∃ v, v ∉ T := by
    by_contra! h
    have he : u = w := funext (fun z => (hT z).mp (h z))
    rw [he, hn] at hm
    norm_num at hm
  have hchoose : ∃ v ∉ T, ∀ z ∈ fractional w u, z = v := by
    by_cases hnonempty : (fractional w u).Nonempty
    · obtain ⟨v, hv⟩ := hnonempty
      have hsub : ({v} : Finset V) ⊆ fractional w u := by
        intro z hz
        have he := Finset.mem_singleton.mp hz
        subst z
        exact hv
      have he : ({v} : Finset V) = fractional w u :=
        Finset.eq_of_subset_of_card_le hsub (by simpa using hc)
      have hvT : v ∉ T := fun h => (mem_fractional.mp hv).2.ne ((hT v).mp h)
      refine ⟨v, hvT, ?_⟩
      intro z hz
      apply Finset.mem_singleton.mp
      rwa [he]
    · obtain ⟨v, hv⟩ := hex
      exact ⟨v, hv, fun z hz => (hnonempty ⟨z, hz⟩).elim⟩
  obtain ⟨v, hv, huniq⟩ := hchoose
  have hz0 (z : V) (hz : z ∉ T) (hzv : z ≠ v) : u z = 0 := by
    by_contra hne
    have hz' : z ∈ fractional w u := mem_fractional.mpr
      ⟨lt_of_le_of_ne (hu z).1 (fun he => hne he.symm),
        lt_of_le_of_ne (hu z).2 (fun he => hz ((hT z).mpr he))⟩
    exact hzv (huniq z hz')
  have hrepr : atCapacity w T v (u v) = u := by
    funext z
    by_cases hz : z ∈ T
    · simp [atCapacity, hz, (hT z).mp hz]
    · by_cases hzv : z = v
      · subst z
        simp [atCapacity, hv]
      · simp [atCapacity, hz, hzv, hz0 z hz hzv]
  have hsum := atCapacity_sum w T v (u v) hv
  rw [hrepr, hm] at hsum
  have hr : 1 / 2 - mass w T = u v := by linarith only [hsum]
  refine ⟨T, v, ⟨hv, ?_, ?_⟩, ?_⟩
  · linarith only [hr, (hu v).1]
  · linarith only [hr, (hu v).2]
  · simpa only [fill, hr] using hrepr

private def rejects (w : V → ℝ) : Prop :=
  ∀ (T : Finset V) (v : V), usable w T v →
    1 < 25 * energy (fill w T v)

private theorem test_iff {w : V → ℝ} (hw : ∀ z, 0 ≤ w z)
    (hn : (∑ z, w z) = 1) :
    (∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧
      (∑ z, s z) = 1 / 2 ∧ 25 * energy s ≤ 1) ↔ ¬ rejects w := by
  classical
  constructor
  · rintro ⟨s, hs, hm, he⟩ hbad
    obtain ⟨u, hu, hm', he', hc⟩ := round_to_one w s hs
    obtain ⟨T, v, hTv, hfill⟩ := sparse_fill hn hu (hm'.trans hm) hc
    have hle : 25 * energy (fill w T v) ≤ 1 := by
      rw [hfill]
      exact le_trans (mul_le_mul_of_nonneg_left he' (by norm_num)) he
    exact (not_lt_of_ge hle) (hbad T v hTv)
  · intro hbad
    by_contra hnone
    apply hbad
    intro T v hTv
    apply lt_of_not_ge
    intro hq
    obtain ⟨hs, hm⟩ := fill_spec hw hTv
    exact hnone ⟨fill w T v, hs, hm, hq⟩

private def leftSide : Finset V := by
  classical
  exact Finset.univ.filter (fun z => match z with
    | Sum.inl _ => True
    | Sum.inr _ => False)

private def inputs (w : V → ℝ) : Prop :=
  (∀ z, 0 ≤ w z) ∧ (∑ z, w z) = 1 ∧
  0 < w (Sum.inr 0) + w (Sum.inr 1) ∧
  0 < w (Sum.inr 3) + w (Sum.inr 4) ∧
  0 < w (Sum.inr 1) + w (Sum.inr 6) ∧
  0 < w (Sum.inr 4) + w (Sum.inr 7) ∧
  w (Sum.inr 0) + w (Sum.inr 2) + w (Sum.inr 4) + w (Sum.inr 7) ≤
    w (Sum.inr 1) + w (Sum.inr 3) + w (Sum.inr 5) + w (Sum.inr 6) ∧
  4 < 25 * energy w ∧
  (∀ I ∈ maximalIndependent, mass w I < 2 / 5)

def H1 : Prop :=
  ∀ w : V → ℝ, inputs w → mass w leftSide ≤ 1 / 2 → ¬ rejects w

def H2 : Prop :=
  ∀ w : V → ℝ, inputs w → 1 / 2 < mass w leftSide → ¬ rejects w

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1.H1 := by
  classical
  intro h1 h2
  unfold OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1.H1
  try dsimp only
  intro w hw hn h01 h34 h16 h47 hbal hq hI
  have hq' : 4 < 25 * energy w := by
    calc
      4 < _ := hq
      _ = 25 * energy w := by
        apply congrArg (fun e : ℝ => 25 * e)
        unfold energy
        refine Finset.sum_congr rfl (fun x _ => ?_)
        refine Finset.sum_congr rfl (fun y _ => ?_)
        exact same_ite _ _ _ _ _
  have hI' : ∀ I : Finset V, independent I → mass w I < 2 / 5 := by
    intro I hi
    exact hI I hi
  have hin : inputs w :=
    ⟨hw, hn, h01, h34, h16, h47, hbal, hq', (independent_tests hw).mp hI'⟩
  have htest : ¬ rejects w := by
    rcases le_or_gt (mass w leftSide) (1 / 2) with hle | hgt
    · exact h1 w hin hle
    · exact h2 w hin hgt
  obtain ⟨s, hs, hm, he⟩ := (test_iff hw hn).mpr htest
  refine ⟨s, hs, hm, ?_⟩
  calc
    _ = 25 * energy s := by
      apply congrArg (fun e : ℝ => 25 * e)
      unfold energy
      refine Finset.sum_congr rfl (fun x _ => ?_)
      refine Finset.sum_congr rfl (fun y _ => ?_)
      exact same_ite _ _ _ _ _
    _ ≤ 1 := he

end OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H1_R2
