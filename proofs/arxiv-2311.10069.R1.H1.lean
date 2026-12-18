import OMAReductions.R_arxiv_2311_10069_R1

-- Credit: @dynamicwebpaige

/-!
# Proof of H1 for Matolcsi–Ruzsa–Varga–Zsámboki Conjecture 1 (`arxiv-2311.10069.R1.H1`)

We construct the 7-vertex Moser spindle `S = {o, a₁, b₁, c₁, a₂, b₂, c₂} ⊆ ℝ²` in exact
closed-form radical coordinates using only `√3` and `√11`:
- Rhombus 1: `o = (0, 0)`, `a₁ = (√3 / 2, 1 / 2)`, `b₁ = (√3 / 2, -1 / 2)`, `c₁ = (√3, 0)`.
- Rhombus 2: image of Rhombus 1 under the exact Euclidean rotation `R` fixing `o` with
  `cos θ = 5 / 6` and `sin θ = √11 / 6`, giving `a₂ = R(a₁)`, `b₂ = R(b₁)`, `c₂ = R(c₁)`.
- Cross edge: `dist c₁ c₂ = 1`.

All 7 vertices are pairwise distinct (`S.card = 7`), and every independent subset `I ⊆ S`
has `I.card ≤ 2` (if `o ∈ I` then `I ⊆ {o, c₁, c₂}` with `dist c₁ c₂ = 1`; if `o ∉ I`
then `I` splits across the two unit triangles `{a₁, b₁, c₁}` and `{a₂, b₂, c₂}`).
Applying LP weak duality from `R1` yields `7 / 2 ≤ fracChrom S`.
-/

namespace OMA.Proof_arxiv_2311_10069_R1_H1

open OMA.S_arxiv_2311_10069
open OMA.R_arxiv_2311_10069_R1

private noncomputable def pt (x y : ℝ) : P := WithLp.toLp 2 ![x, y]

private lemma pt_zero (x y : ℝ) : pt x y 0 = x := rfl
private lemma pt_one (x y : ℝ) : pt x y 1 = y := rfl

private noncomputable def s3 : ℝ := Real.sqrt 3
private noncomputable def s11 : ℝ := Real.sqrt 11

private lemma s3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma s11_sq : s11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
private lemma s3_pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)
private lemma s11_pos : 0 < s11 := Real.sqrt_pos.mpr (by norm_num)

private lemma s11_mul_s3_gt5 : 5 < s11 * s3 := by
  have hsq : (s11 * s3) ^ 2 = 33 := by
    calc (s11 * s3) ^ 2 = s11 ^ 2 * s3 ^ 2 := by ring
      _ = 11 * 3 := by rw [s11_sq, s3_sq]
      _ = 33 := by norm_num
  have hpos : 0 < s11 * s3 := mul_pos s11_pos s3_pos
  nlinarith

private lemma s11_mul_s3_lt11 : s11 * s3 < 11 := by
  have hsq : (s11 * s3) ^ 2 = 33 := by
    calc (s11 * s3) ^ 2 = s11 ^ 2 * s3 ^ 2 := by ring
      _ = 11 * 3 := by rw [s11_sq, s3_sq]
      _ = 33 := by norm_num
  have hpos : 0 < s11 * s3 := mul_pos s11_pos s3_pos
  nlinarith

private noncomputable def rot (p : P) : P :=
  pt ((5 * p 0 - s11 * p 1) / 6) ((s11 * p 0 + 5 * p 1) / 6)

private lemma dist_rot (p q : P) : dist (rot p) (rot q) = dist p q := by
  have hsq : dist (rot p) (rot q) ^ 2 = dist p q ^ 2 := by
    rw [dist_sq_eq_coords, dist_sq_eq_coords]
    simp only [rot, pt_zero, pt_one]
    have hid :
        ((5 * p 0 - s11 * p 1) / 6 - (5 * q 0 - s11 * q 1) / 6) ^ 2 +
          ((s11 * p 0 + 5 * p 1) / 6 - (s11 * q 0 + 5 * q 1) / 6) ^ 2 =
        ((25 + s11 ^ 2) / 36) * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by ring
    rw [hid, s11_sq]
    ring
  nlinarith [dist_nonneg (x := rot p) (y := rot q), dist_nonneg (x := p) (y := q)]

private noncomputable def o : P := pt 0 0
private noncomputable def a1 : P := pt (s3 / 2) (1 / 2)
private noncomputable def b1 : P := pt (s3 / 2) (-1 / 2)
private noncomputable def c1 : P := pt s3 0
private noncomputable def a2 : P := rot a1
private noncomputable def b2 : P := rot b1
private noncomputable def c2 : P := rot c1

private lemma rot_o : rot o = o := by
  ext i
  fin_cases i <;> simp [rot, o, pt]

private lemma dist_o_a1 : dist o a1 = 1 := by
  rw [dist_eq_one_iff]
  simp only [o, a1, pt_zero, pt_one]
  nlinarith [s3_sq]

private lemma dist_o_b1 : dist o b1 = 1 := by
  rw [dist_eq_one_iff]
  simp only [o, b1, pt_zero, pt_one]
  nlinarith [s3_sq]

private lemma dist_a1_b1 : dist a1 b1 = 1 := by
  rw [dist_eq_one_iff]
  simp only [a1, b1, pt_zero, pt_one]
  norm_num

private lemma dist_a1_c1 : dist a1 c1 = 1 := by
  rw [dist_eq_one_iff]
  simp only [a1, c1, pt_zero, pt_one]
  nlinarith [s3_sq]

private lemma dist_b1_c1 : dist b1 c1 = 1 := by
  rw [dist_eq_one_iff]
  simp only [b1, c1, pt_zero, pt_one]
  nlinarith [s3_sq]

private lemma dist_o_a2 : dist o a2 = 1 := by
  rw [← rot_o, a2, dist_rot, dist_o_a1]

private lemma dist_o_b2 : dist o b2 = 1 := by
  rw [← rot_o, b2, dist_rot, dist_o_b1]

private lemma dist_a2_b2 : dist a2 b2 = 1 := by
  rw [a2, b2, dist_rot, dist_a1_b1]

private lemma dist_a2_c2 : dist a2 c2 = 1 := by
  rw [a2, c2, dist_rot, dist_a1_c1]

private lemma dist_b2_c2 : dist b2 c2 = 1 := by
  rw [b2, c2, dist_rot, dist_b1_c1]

private lemma dist_c1_c2 : dist c1 c2 = 1 := by
  rw [dist_eq_one_iff]
  simp only [c1, c2, rot, pt_zero, pt_one]
  have hid : (s3 - (5 * s3 - s11 * 0) / 6) ^ 2 + (0 - (s11 * s3 + 5 * 0) / 6) ^ 2 =
      s3 ^ 2 * (1 + s11 ^ 2) / 36 := by ring
  rw [hid, s3_sq, s11_sq]
  norm_num

private lemma b1_y_lt_o : b1 1 < o 1 := by
  simp only [b1, o, pt_one]
  norm_num

private lemma o_y_eq_c1 : o 1 = c1 1 := by
  simp only [o, c1, pt_one]

private lemma o_x_lt_c1 : o 0 < c1 0 := by
  simp only [o, c1, pt_zero]
  exact s3_pos

private lemma c1_y_lt_b2 : c1 1 < b2 1 := by
  simp only [c1, b2, rot, b1, pt_zero, pt_one]
  linarith [s11_mul_s3_gt5]

private lemma b2_y_lt_a1 : b2 1 < a1 1 := by
  simp only [b2, rot, b1, a1, pt_zero, pt_one]
  linarith [s11_mul_s3_lt11]

private lemma a1_y_lt_a2 : a1 1 < a2 1 := by
  simp only [a1, a2, rot, pt_zero, pt_one]
  linarith [s11_mul_s3_gt5]

private lemma a2_y_lt_c2 : a2 1 < c2 1 := by
  simp only [a2, c2, rot, a1, c1, pt_zero, pt_one]
  linarith [s11_mul_s3_gt5]

private lemma ne_of_y_lt {p q : P} (h : p 1 < q 1) : p ≠ q :=
  fun heq => by rw [heq] at h; exact lt_irrefl _ h

private lemma ne_of_x_lt {p q : P} (h : p 0 < q 0) : p ≠ q :=
  fun heq => by rw [heq] at h; exact lt_irrefl _ h

noncomputable def spindle : Finset P := {o, a1, b1, c1, a2, b2, c2}

lemma spindle_card : spindle.card = 7 := by
  have hy1 : b1 1 < o 1 := b1_y_lt_o
  have hy2 : o 1 = c1 1 := o_y_eq_c1
  have hy3 : c1 1 < b2 1 := c1_y_lt_b2
  have hy4 : b2 1 < a1 1 := b2_y_lt_a1
  have hy5 : a1 1 < a2 1 := a1_y_lt_a2
  have hy6 : a2 1 < c2 1 := a2_y_lt_c2
  have ho_a1 : o ≠ a1 := ne_of_y_lt (by linarith)
  have ho_b1 : o ≠ b1 := (ne_of_y_lt hy1).symm
  have ho_c1 : o ≠ c1 := ne_of_x_lt o_x_lt_c1
  have ho_a2 : o ≠ a2 := ne_of_y_lt (by linarith)
  have ho_b2 : o ≠ b2 := ne_of_y_lt (by linarith)
  have ho_c2 : o ≠ c2 := ne_of_y_lt (by linarith)
  have ha1_b1 : a1 ≠ b1 := (ne_of_y_lt (by linarith)).symm
  have ha1_c1 : a1 ≠ c1 := (ne_of_y_lt (by linarith)).symm
  have ha1_a2 : a1 ≠ a2 := ne_of_y_lt hy5
  have ha1_b2 : a1 ≠ b2 := (ne_of_y_lt hy4).symm
  have ha1_c2 : a1 ≠ c2 := ne_of_y_lt (by linarith)
  have hb1_c1 : b1 ≠ c1 := ne_of_y_lt (by linarith)
  have hb1_a2 : b1 ≠ a2 := ne_of_y_lt (by linarith)
  have hb1_b2 : b1 ≠ b2 := ne_of_y_lt (by linarith)
  have hb1_c2 : b1 ≠ c2 := ne_of_y_lt (by linarith)
  have hc1_a2 : c1 ≠ a2 := ne_of_y_lt (by linarith)
  have hc1_b2 : c1 ≠ b2 := ne_of_y_lt hy3
  have hc1_c2 : c1 ≠ c2 := ne_of_y_lt (by linarith)
  have ha2_b2 : a2 ≠ b2 := (ne_of_y_lt (by linarith)).symm
  have ha2_c2 : a2 ≠ c2 := ne_of_y_lt hy6
  have hb2_c2 : b2 ≠ c2 := ne_of_y_lt (by linarith)
  unfold spindle
  rw [Finset.card_insert_of_notMem (by simp [ho_a1, ho_b1, ho_c1, ho_a2, ho_b2, ho_c2]),
    Finset.card_insert_of_notMem (by simp [ha1_b1, ha1_c1, ha1_a2, ha1_b2, ha1_c2]),
    Finset.card_insert_of_notMem (by simp [hb1_c1, hb1_a2, hb1_b2, hb1_c2]),
    Finset.card_insert_of_notMem (by simp [hc1_a2, hc1_b2, hc1_c2]),
    Finset.card_insert_of_notMem (by simp [ha2_b2, ha2_c2]),
    Finset.card_pair hb2_c2]

private lemma card_inter_pair_le_one {I : Finset P} (hI : Indep I) {x y : P}
    (hxy : dist x y = 1) : (I ∩ {x, y}).card ≤ 1 := by
  by_contra h
  have h1 : 1 < (I ∩ {x, y}).card := by omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h1
  rw [Finset.mem_inter] at hu hv
  have hu' : u = x ∨ u = y := by simpa using hu.2
  have hv' : v = x ∨ v = y := by simpa using hv.2
  rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
  · exact huv rfl
  · exact hI _ hu.1 _ hv.1 hxy
  · exact hI _ hu.1 _ hv.1 (by rw [dist_comm]; exact hxy)
  · exact huv rfl

private lemma card_inter_triple_le_one {I : Finset P} (hI : Indep I) {x y z : P}
    (hxy : dist x y = 1) (hxz : dist x z = 1) (hyz : dist y z = 1) :
    (I ∩ {x, y, z}).card ≤ 1 := by
  by_contra h
  have h1 : 1 < (I ∩ {x, y, z}).card := by omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h1
  rw [Finset.mem_inter] at hu hv
  have hu' : u = x ∨ u = y ∨ u = z := by simpa using hu.2
  have hv' : v = x ∨ v = y ∨ v = z := by simpa using hv.2
  rcases hu' with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl
  · exact huv rfl
  · exact hI _ hu.1 _ hv.1 hxy
  · exact hI _ hu.1 _ hv.1 hxz
  · exact hI _ hu.1 _ hv.1 (by rw [dist_comm]; exact hxy)
  · exact huv rfl
  · exact hI _ hu.1 _ hv.1 hyz
  · exact hI _ hu.1 _ hv.1 (by rw [dist_comm]; exact hxz)
  · exact hI _ hu.1 _ hv.1 (by rw [dist_comm]; exact hyz)
  · exact huv rfl

lemma spindle_indep_le_two : ∀ I ∈ spindle.powerset, Indep I → I.card ≤ 2 := by
  intro I hI_mem hI
  have hsub : I ⊆ spindle := Finset.mem_powerset.mp hI_mem
  by_cases ho : o ∈ I
  · have hsub' : I ⊆ insert o (I ∩ {c1, c2}) := by
      intro x hx
      have hxS : x ∈ spindle := hsub hx
      simp only [spindle, Finset.mem_insert, Finset.mem_singleton] at hxS
      rcases hxS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Finset.mem_insert_self o _
      · exact False.elim (hI o ho a1 hx dist_o_a1)
      · exact False.elim (hI o ho b1 hx dist_o_b1)
      · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hx, by simp⟩)
      · exact False.elim (hI o ho a2 hx dist_o_a2)
      · exact False.elim (hI o ho b2 hx dist_o_b2)
      · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hx, by simp⟩)
    have hpair := card_inter_pair_le_one hI dist_c1_c2
    calc I.card
        ≤ (insert o (I ∩ {c1, c2})).card := Finset.card_le_card hsub'
      _ ≤ (I ∩ {c1, c2}).card + 1 := Finset.card_insert_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add_right hpair 1
      _ = 2 := rfl
  · have hsub' : I ⊆ (I ∩ {a1, b1, c1}) ∪ (I ∩ {a2, b2, c2}) := by
      intro x hx
      have hxS : x ∈ spindle := hsub hx
      simp only [spindle, Finset.mem_insert, Finset.mem_singleton] at hxS
      rcases hxS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact False.elim (ho hx)
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, by simp⟩)
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, by simp⟩)
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, by simp⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by simp⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by simp⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by simp⟩)
    have ht1 := card_inter_triple_le_one hI dist_a1_b1 dist_a1_c1 dist_b1_c1
    have ht2 := card_inter_triple_le_one hI dist_a2_b2 dist_a2_c2 dist_b2_c2
    calc I.card
        ≤ ((I ∩ {a1, b1, c1}) ∪ (I ∩ {a2, b2, c2})).card := Finset.card_le_card hsub'
      _ ≤ (I ∩ {a1, b1, c1}).card + (I ∩ {a2, b2, c2}).card := Finset.card_union_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add ht1 ht2
      _ = 2 := rfl

end OMA.Proof_arxiv_2311_10069_R1_H1

theorem OMA.solution : OMA.R_arxiv_2311_10069_R1.H1 := by
  refine ⟨OMA.Proof_arxiv_2311_10069_R1_H1.spindle, ?_⟩
  have h := OMA.R_arxiv_2311_10069_R1.card_div_le_fracChrom
    OMA.Proof_arxiv_2311_10069_R1_H1.spindle 2 (by norm_num)
    OMA.Proof_arxiv_2311_10069_R1_H1.spindle_indep_le_two
  rw [OMA.Proof_arxiv_2311_10069_R1_H1.spindle_card] at h
  simpa using h
