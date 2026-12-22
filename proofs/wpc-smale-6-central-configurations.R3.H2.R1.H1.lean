import OMAReductions.R_wpc_smale_6_central_configurations_R3_H2_R1

-- Credit: @longvvy

/-!
# Collinear central configurations

The Euler–Moulton argument only needs uniqueness for each ordering. Center the
real coordinates and choose the unit of length so that acceleration equals
minus position. At a maximum of the difference of two solutions with the
same ordering, every other body contributes at least as much acceleration
in the first solution. The maximum is therefore nonpositive.
-/

open Finset OMA.S_wpc_smale_6_central_configurations

namespace CollinearSmale

variable {n : ℕ}

private noncomputable def grav (d : ℝ) : ℝ := d / |d| ^ 3

private noncomputable def force (m x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j ∈ univ.erase i, m j * grav (x j - x i)

private lemma grav_pos {d : ℝ} (hd : 0 < d) : 0 < grav d :=
  div_pos hd (pow_pos (abs_pos.mpr hd.ne') _)

private lemma grav_neg (d : ℝ) : grav (-d) = -grav d := by
  rw [grav, grav, abs_neg, neg_div]

private lemma grav_antitone_pos {d e : ℝ} (hd : 0 < d) (h : d ≤ e) :
    grav e ≤ grav d := by
  have he := hd.trans_le h
  have eq (u : ℝ) (hu : 0 < u) : grav u = 1 / u ^ 2 := by
    rw [grav, abs_of_pos hu]
    field_simp
  rw [eq d hd, eq e he]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by gcongr)

private lemma grav_antitone {d e : ℝ} (h : d ≤ e) (hs : 0 < d ∨ e < 0) :
    grav e ≤ grav d := by
  rcases hs with hd | he
  · exact grav_antitone_pos hd h
  · have ha := grav_antitone_pos (neg_pos.mpr he) (neg_le_neg h)
    rwa [grav_neg, grav_neg, neg_le_neg_iff] at ha

private def Normalized (m x : Fin n → ℝ) : Prop :=
  Function.Injective x ∧ ∀ i, force m x i = -x i

private def ordering (x : Fin n → ℝ) : Fin n → Fin n → Prop :=
  fun i j => x i < x j

private lemma compare_normal {m x y : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (hx : Normalized m x) (hy : Normalized m y) (ho : ordering x = ordering y) :
    ∀ k, x k ≤ y k := by
  intro k
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun j => x j - y j) ⟨k, mem_univ _⟩
  have hf : force m y i ≤ force m x i := by
    apply sum_le_sum
    intro j hj
    apply mul_le_mul_of_nonneg_left _ (hm j).le
    apply grav_antitone
    · linarith [hi j (mem_univ j)]
    · rcases lt_or_gt_of_ne (hx.1.ne (mem_erase.mp hj).1) with h | h
      · have hyji : y j < y i := by
          change ordering y j i
          rw [← ho]
          exact h
        exact Or.inr (sub_neg.mpr hyji)
      · exact Or.inl (sub_pos.mpr h)
  rw [hy.2 i, hx.2 i] at hf
  linarith [hi k (mem_univ k)]

private lemma coefficient_neg {m x : Fin n → ℝ} (hn : 3 ≤ n)
    (hm : ∀ i, 0 < m i) (hx : Function.Injective x) {L c : ℝ}
    (he : ∀ i, force m x i = L * (x i - c)) : L < 0 := by
  have ne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  have more (i : Fin n) : (univ.erase i).Nonempty := by
    rw [← card_pos, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    omega
  obtain ⟨a, _, ha⟩ := exists_min_image univ x ne
  obtain ⟨b, _, hb⟩ := exists_max_image univ x ne
  have hp : 0 < force m x a := by
    apply sum_pos _ (more a)
    intro j hj
    have hja := hx.ne (mem_erase.mp hj).1
    exact mul_pos (hm j) (grav_pos (sub_pos.mpr ((ha j (mem_univ _)).lt_of_ne hja.symm)))
  have hq : force m x b < 0 := by
    apply sum_neg _ (more b)
    intro j hj
    have hjb := hx.ne (mem_erase.mp hj).1
    have hd := (hb j (mem_univ _)).lt_of_ne hjb
    rw [← neg_sub (x b) (x j), grav_neg]
    exact mul_neg_of_pos_of_neg (hm j) (neg_neg_of_pos (grav_pos (sub_pos.mpr hd)))
  rw [he] at hp hq
  by_contra! hL
  exact (not_lt.mpr (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (ha b (mem_univ _)) c) hL)) (hq.trans hp)

private lemma scale_grav {a : ℝ} (ha : 0 < a) (d : ℝ) :
    grav (a * d) = grav d / a ^ 2 := by
  rw [grav, grav, abs_mul, abs_of_pos ha, mul_pow]
  by_cases hd : d = 0
  · simp [hd]
  have hab := (abs_pos.mpr hd).ne'
  field_simp

private lemma normalize {m x : Fin n → ℝ} (hn : 3 ≤ n)
    (hm : ∀ i, 0 < m i) (hx : Function.Injective x) {L c : ℝ}
    (he : ∀ i, force m x i = L * (x i - c)) :
    ∃ a : ℝ, 0 < a ∧ Normalized m (fun i => a * (x i - c)) := by
  have hL := neg_pos.mpr (coefficient_neg hn hm hx he)
  let a := (-L) ^ (3⁻¹ : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos hL _
  have ha3 : a ^ 3 = -L := by
    simpa using Real.rpow_inv_natCast_pow hL.le (by decide : (3 : ℕ) ≠ 0)
  refine ⟨a, ha, ?_, ?_⟩
  · intro i j hij
    exact hx (sub_left_inj.mp (mul_left_cancel₀ ha.ne' hij))
  · intro i
    calc
      force m (fun j => a * (x j - c)) i = force m x i / a ^ 2 := by
        rw [force, force, sum_div]
        apply sum_congr rfl
        intro j _
        rw [← mul_sub, sub_sub_sub_cancel_right, scale_grav ha, mul_div_assoc]
      _ = -(a * (x i - c)) := by
        rw [he, show L = -(a ^ 3) by linarith only [ha3]]
        field_simp

private lemma project {m : Fin n → ℝ} {q : Fin n → ℂ} {z v : ℂ}
    (hv : v ≠ 0) (x : Fin n → ℝ) (line : ∀ i, q i = z + (x i : ℂ) * v)
    (hq : IsCentralConfiguration m q) :
    Function.Injective x ∧ ∃ L c : ℝ, ∀ i, force m x i = L * (x i - c) := by
  obtain ⟨hinj, l, hl⟩ := hq
  have hx : Function.Injective x := by
    intro i j hij
    apply hinj
    rw [line i, line j, hij]
  refine ⟨hx, ‖v‖ ^ 3 * l, ((centreOfMass m q - z) / v).re, ?_⟩
  intro i
  have ht := congrArg (fun u : ℂ => (u / v).re) (hl i)
  rw [sum_div, Complex.re_sum, smul_div_assoc, Complex.smul_re] at ht
  have hd : (q i - centreOfMass m q) / v =
      (x i : ℂ) - (centreOfMass m q - z) / v := by
    rw [line i]
    field_simp
    ring
  rw [hd, Complex.sub_re, Complex.ofReal_re, smul_eq_mul] at ht
  rw [mul_assoc, ← ht, mul_sum, force]
  apply sum_congr rfl
  intro j hj
  have hdiff : q j - q i = ((x j - x i : ℝ) : ℂ) * v := by
    rw [line j, line i, Complex.ofReal_sub]
    ring
  rw [hdiff, smul_div_assoc, mul_div_cancel_right₀ _ hv, Complex.smul_re,
    Complex.ofReal_re, norm_mul, Complex.norm_real, Real.norm_eq_abs, smul_eq_mul, grav]
  have hv' := (norm_pos_iff.mpr hv).ne'
  have hd' := (abs_pos.mpr (sub_ne_zero.mpr (hx.ne (mem_erase.mp hj).1))).ne'
  field_simp

end CollinearSmale

open CollinearSmale

theorem OMA.solution : OMA.R_wpc_smale_6_central_configurations_R3_H2_R1.H1 := by
  classical
  intro n hn m hm
  have hf : Set.Finite {x : Fin n → ℝ | CollinearSmale.Normalized m x} := by
    refine Set.Finite.of_injOn (f := CollinearSmale.ordering)
      (fun _ _ => Set.mem_univ _) ?_ (Set.finite_univ)
    intro x hx y hy h
    exact funext fun i => le_antisymm (compare_normal hm hx hy h i)
      (compare_normal hm hy hx h.symm i)
  let embed := fun x : Fin n → ℝ => fun i => (x i : ℂ)
  refine ⟨hf.toFinset.image embed, ?_⟩
  rintro q hq ⟨z, v, hv, hline⟩
  choose x line using hline
  obtain ⟨hx, L, c, he⟩ := CollinearSmale.project hv x line hq
  obtain ⟨a, ha, hnormal⟩ := CollinearSmale.normalize hn hm hx he
  refine ⟨embed (fun i => a * (x i - c)),
    mem_image.mpr ⟨_, hf.mem_toFinset.mpr hnormal, rfl⟩,
    v / (a : ℂ), z + (c : ℂ) * v, div_ne_zero hv (by exact_mod_cast ha.ne'), ?_⟩
  intro i
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  dsimp only [embed]
  rw [line i, Complex.ofReal_mul, Complex.ofReal_sub]
  field_simp
  ring
