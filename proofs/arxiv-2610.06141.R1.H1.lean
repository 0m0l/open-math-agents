import OMAReductions.R_arxiv_2610_06141_R1

-- Credit: @dynamicwebpaige

namespace OMA.Proof_arxiv_2610_06141_R1_H1

private def mk2 {α : Type*} (x0 x1 : α) : Fin 2 → α
  | 0 => x0
  | 1 => x1

private def mk3 {α : Type*} (x0 x1 x2 : α) : Fin 3 → α
  | 0 => x0
  | 1 => x1
  | 2 => x2

private def mk4 {α : Type*} (x0 x1 x2 x3 : α) : Fin 4 → α
  | 0 => x0
  | 1 => x1
  | 2 => x2
  | 3 => x3

private lemma fin_eq_last_or_castSucc {k : ℕ} (x : Fin (k + 1)) :
    x = Fin.last k ∨ ∃ y : Fin k, x = y.castSucc :=
  Fin.lastCases (Or.inl rfl) (fun y => Or.inr ⟨y, rfl⟩) x

private def det2 (p q : ℝ × ℝ) : ℝ := p.1 * q.2 - p.2 * q.1

private lemma disjoint_map_emb {α β : Type*} (e : α ↪ β) {s t : Finset α}
    (h : Disjoint s t) : Disjoint (s.map e) (t.map e) := by
  rw [Finset.disjoint_left] at h ⊢
  intro x hx1 hx2
  rw [Finset.mem_map] at hx1 hx2
  obtain ⟨a, ha, rfl⟩ := hx1
  obtain ⟨b, hb, hba⟩ := hx2
  exact h ha (by rwa [← e.injective hba])

private def HasDomination (N : ℕ) (w : Fin N → ℝ × ℝ) : Prop :=
  ∃ (A : Fin (N - 2) → Finset (Fin N)) (k : Fin (N - 2) → Fin N)
    (v : Fin (N - 2) → (Fin N → ℝ)),
    (Pairwise fun i j => Disjoint (A i) (A j)) ∧
    (∀ i, (∑ l : Fin N, v i l * (w l).1 = 0) ∧ (∑ l : Fin N, v i l * (w l).2 = 0)) ∧
    (∀ i, |v i (k i)| = 1) ∧
    (∀ i l, |v i l| ≤ 1) ∧
    (∀ i l, l ∉ A i → |v i l| ≤ 1 / 2)

private lemma hasDomination_of_gl2 {N : ℕ} {w : Fin N → ℝ × ℝ}
    (p q r s : ℝ) (hdet : p * s - q * r ≠ 0)
    (h : HasDomination N fun l => (p * (w l).1 + q * (w l).2, r * (w l).1 + s * (w l).2)) :
    HasDomination N w := by
  obtain ⟨A, k, v, hdisj, hker, hvk, hv1, hvhalf⟩ := h
  refine ⟨A, k, v, hdisj, fun i => ?_, hvk, hv1, hvhalf⟩
  obtain ⟨h1, h2⟩ := hker i
  set X := ∑ l : Fin N, v i l * (w l).1
  set Y := ∑ l : Fin N, v i l * (w l).2
  have h1' : p * X + q * Y = 0 := by
    have : p * X + q * Y = ∑ l : Fin N, v i l * (p * (w l).1 + q * (w l).2) := by
      simp only [X, Y, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [this, h1]
  have h2' : r * X + s * Y = 0 := by
    have : r * X + s * Y = ∑ l : Fin N, v i l * (r * (w l).1 + s * (w l).2) := by
      simp only [X, Y, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [this, h2]
  have hX : (p * s - q * r) * X = 0 := by
    calc (p * s - q * r) * X = s * (p * X + q * Y) - q * (r * X + s * Y) := by ring
      _ = 0 := by rw [h1', h2']; ring
  have hY : (p * s - q * r) * Y = 0 := by
    calc (p * s - q * r) * Y = p * (r * X + s * Y) - r * (p * X + q * Y) := by ring
      _ = 0 := by rw [h1', h2']; ring
  exact ⟨(mul_eq_zero.mp hX).resolve_left hdet, (mul_eq_zero.mp hY).resolve_left hdet⟩

private lemma hasDomination_of_perm_sign {N : ℕ} {w : Fin N → ℝ × ℝ}
    (σ : Equiv.Perm (Fin N)) (ε : Fin N → ℝ) (hε : ∀ l, |ε l| = 1)
    (h : HasDomination N fun l => (ε l * (w (σ l)).1, ε l * (w (σ l)).2)) :
    HasDomination N w := by
  obtain ⟨A, k, v, hdisj, hker, hvk, hv1, hvhalf⟩ := h
  refine ⟨fun i => (A i).map σ.toEmbedding, fun i => σ (k i),
    fun i l => ε (σ.symm l) * v i (σ.symm l), ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact disjoint_map_emb σ.toEmbedding (hdisj hij)
  · intro i
    obtain ⟨h1, h2⟩ := hker i
    constructor
    · calc ∑ l : Fin N, ε (σ.symm l) * v i (σ.symm l) * (w l).1
          = ∑ l : Fin N, ε (σ.symm (σ l)) * v i (σ.symm (σ l)) * (w (σ l)).1 :=
            (Equiv.sum_comp σ _).symm
        _ = ∑ l : Fin N, v i l * (ε l * (w (σ l)).1) := by
            refine Finset.sum_congr rfl fun l _ => by simp only [Equiv.symm_apply_apply]; ring
        _ = 0 := h1
    · calc ∑ l : Fin N, ε (σ.symm l) * v i (σ.symm l) * (w l).2
          = ∑ l : Fin N, ε (σ.symm (σ l)) * v i (σ.symm (σ l)) * (w (σ l)).2 :=
            (Equiv.sum_comp σ _).symm
        _ = ∑ l : Fin N, v i l * (ε l * (w (σ l)).2) := by
            refine Finset.sum_congr rfl fun l _ => by simp only [Equiv.symm_apply_apply]; ring
        _ = 0 := h2
  · intro i
    simp only [Equiv.symm_apply_apply, abs_mul, hε, one_mul]
    exact hvk i
  · intro i l
    rw [abs_mul, hε, one_mul]
    exact hv1 i (σ.symm l)
  · intro i l hl
    rw [abs_mul, hε, one_mul]
    have hnot : σ.symm l ∉ A i := by
      intro hmem
      apply hl
      rw [Finset.mem_map]
      exact ⟨σ.symm l, hmem, by simp⟩
    exact hvhalf i (σ.symm l) hnot

private lemma domination_N3 (w : Fin 3 → ℝ × ℝ)
    (hspan : ∃ i j : Fin 3, det2 (w i) (w j) ≠ 0) :
    HasDomination 3 w := by
  let u : Fin 3 → ℝ := mk3 (det2 (w 1) (w 2)) (det2 (w 2) (w 0)) (det2 (w 0) (w 1))
  have hu1 : ∑ l : Fin 3, u l * (w l).1 = 0 := by
    rw [Fin.sum_univ_three]
    dsimp [u, mk3, det2]
    ring
  have hu2 : ∑ l : Fin 3, u l * (w l).2 = 0 := by
    rw [Fin.sum_univ_three]
    dsimp [u, mk3, det2]
    ring
  have hu_ne : ∃ l : Fin 3, u l ≠ 0 := by
    obtain ⟨i, j, hij⟩ := hspan
    fin_cases i <;> fin_cases j <;> dsimp [det2] at hij
    · exact absurd (by ring) hij
    · exact ⟨2, by dsimp [u, mk3, det2]; exact hij⟩
    · exact ⟨1, by dsimp [u, mk3, det2]; intro h; apply hij; linarith⟩
    · exact ⟨2, by dsimp [u, mk3, det2]; intro h; apply hij; linarith⟩
    · exact absurd (by ring) hij
    · exact ⟨0, by dsimp [u, mk3, det2]; exact hij⟩
    · exact ⟨1, by dsimp [u, mk3, det2]; exact hij⟩
    · exact ⟨0, by dsimp [u, mk3, det2]; intro h; apply hij; linarith⟩
    · exact absurd (by ring) hij
  have huniv_ne : (Finset.univ : Finset (Fin 3)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  obtain ⟨k₀, _, hk₀_max⟩ := Finset.exists_max_image Finset.univ (fun l => |u l|) huniv_ne
  have hk₀_pos : 0 < |u k₀| := by
    obtain ⟨l₀, hl₀⟩ := hu_ne
    exact lt_of_lt_of_le (abs_pos.mpr hl₀) (hk₀_max l₀ (Finset.mem_univ l₀))
  refine ⟨fun _ => Finset.univ, fun _ => k₀, fun _ l => u l / |u k₀|, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact absurd (Fin.ext (by omega)) hij
  · intro _
    constructor
    · simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, hu1, zero_div]
    · simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, hu2, zero_div]
  · intro _
    rw [abs_div, abs_of_pos hk₀_pos, div_self hk₀_pos.ne']
  · intro _ l
    rw [abs_div, abs_of_pos hk₀_pos, div_le_one hk₀_pos]
    exact hk₀_max l (Finset.mem_univ l)
  · intro _ l hl
    exact absurd (Finset.mem_univ l) hl

private lemma domination_N4_normalized (a b c d : ℝ)
    (hb0 : 0 ≤ b) (hba : b ≤ a) (hc0 : 0 ≤ c) (hca : c ≤ a) (hda : |d| ≤ a) (ha1 : a ≤ 1) :
    HasDomination 4 (mk4 (1, 0) (0, 1) (a, b) (c, d)) := by
  let w : Fin 4 → ℝ × ℝ := mk4 (1, 0) (0, 1) (a, b) (c, d)
  have ha0 : 0 ≤ a := le_trans hb0 hba
  have hvec_ker : ∀ (s t : ℝ),
      (∑ l : Fin 4, mk4 (-a * s - c * t) (-b * s - d * t) s t l * (w l).1 = 0) ∧
      (∑ l : Fin 4, mk4 (-a * s - c * t) (-b * s - d * t) s t l * (w l).2 = 0) := by
    intro s t
    constructor <;> (rw [Fin.sum_univ_four]; dsimp [w, mk4]; ring)
  have hvec_scaled_ker : ∀ (s t M : ℝ),
      (∑ l : Fin 4, (mk4 (-a * s - c * t) (-b * s - d * t) s t l / M) * (w l).1 = 0) ∧
      (∑ l : Fin 4, (mk4 (-a * s - c * t) (-b * s - d * t) s t l / M) * (w l).2 = 0) := by
    intro s t M
    obtain ⟨h1, h2⟩ := hvec_ker s t
    constructor
    · simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, h1, zero_div]
    · simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, h2, zero_div]
  by_cases hcaseA : |d| ≤ (1 + b) / 2 ∧ |a * d - b * c| ≤ (a + b) / 2
  · obtain ⟨hd_le, hdet_le⟩ := hcaseA
    have hs_ex : ∃ s : ℝ, |s| ≤ 1 / 2 ∧ |a * s + c| ≤ 1 / 2 ∧ |b * s + d| ≤ 1 / 2 := by
      by_cases hb_zero : b = 0
      · refine ⟨-1 / 2, by norm_num, ?_, ?_⟩
        · rw [abs_le]; constructor <;> linarith
        · rw [hb_zero, zero_mul, zero_add]
          linarith [hd_le]
      · have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb_zero)
        have ha_pos : 0 < a := lt_of_lt_of_le hb_pos hba
        let s : ℝ := max (-1 / 2) (max ((-c - 1 / 2) / a) ((-d - 1 / 2) / b))
        have hs1 : -1 / 2 ≤ s := le_max_left _ _
        have hs2 : (-c - 1 / 2) / a ≤ s := le_trans (le_max_left _ _) (le_max_right _ _)
        have hs3 : (-d - 1 / 2) / b ≤ s := le_trans (le_max_right _ _) (le_max_right _ _)
        have hd_bounds : -(1 + b) / 2 ≤ d ∧ d ≤ (1 + b) / 2 := by
          have := abs_le.mp hd_le
          constructor <;> linarith
        have hdet_bounds : -(a + b) / 2 ≤ a * d - b * c ∧ a * d - b * c ≤ (a + b) / 2 := by
          have := abs_le.mp hdet_le
          constructor <;> linarith
        have hs_upper : s ≤ 1 / 2 := by
          refine max_le (by norm_num) (max_le ?_ ?_)
          · rw [div_le_iff₀ ha_pos]; linarith
          · rw [div_le_iff₀ hb_pos]; linarith
        have hasc_lower : -1 / 2 ≤ a * s + c := by
          have := (div_le_iff₀ ha_pos).mp hs2
          linarith
        have hasc_upper : a * s + c ≤ 1 / 2 := by
          have hle : s ≤ (-c + 1 / 2) / a := by
            refine max_le ?_ (max_le ?_ ?_)
            · rw [le_div_iff₀ ha_pos]; linarith
            · rw [div_le_div_iff_of_pos_right ha_pos]; linarith
            · rw [div_le_div_iff₀ hb_pos ha_pos]; linarith
          have := (le_div_iff₀ ha_pos).mp hle
          linarith
        have hbsd_lower : -1 / 2 ≤ b * s + d := by
          have := (div_le_iff₀ hb_pos).mp hs3
          linarith
        have hbsd_upper : b * s + d ≤ 1 / 2 := by
          have hle : s ≤ (-d + 1 / 2) / b := by
            refine max_le ?_ (max_le ?_ ?_)
            · rw [le_div_iff₀ hb_pos]; linarith
            · rw [div_le_div_iff₀ ha_pos hb_pos]; linarith
            · rw [div_le_div_iff_of_pos_right hb_pos]; linarith
          have := (le_div_iff₀ hb_pos).mp hle
          linarith
        exact ⟨s, abs_le.mpr ⟨by linarith, hs_upper⟩,
          abs_le.mpr ⟨by linarith, hasc_upper⟩,
          abs_le.mpr ⟨by linarith, hbsd_upper⟩⟩
    obtain ⟨s, hs_le, hasc_le, hbsd_le⟩ := hs_ex
    let A : Fin 2 → Finset (Fin 4) := mk2 {0, 1, 2} {3}
    let k : Fin 2 → Fin 4 := mk2 2 3
    let v : Fin 2 → (Fin 4 → ℝ) :=
      mk2 (mk4 (-a * 1 - c * 0) (-b * 1 - d * 0) 1 0)
        (mk4 (-a * s - c * 1) (-b * s - d * 1) s 1)
    refine ⟨A, k, v, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · decide
      · decide
      · exact absurd rfl hij
    · intro i
      fin_cases i
      · exact hvec_ker 1 0
      · exact hvec_ker s 1
    · intro i
      fin_cases i <;> dsimp [v, k, mk2, mk4] <;> norm_num
    · intro i l
      fin_cases i <;> fin_cases l <;> dsimp [v, mk2, mk4]
      · rw [show -a * 1 - c * 0 = -a by ring, abs_neg, abs_of_nonneg ha0]; exact ha1
      · rw [show -b * 1 - d * 0 = -b by ring, abs_neg, abs_of_nonneg hb0]; linarith
      · norm_num
      · norm_num
      · rw [show -a * s - c * 1 = -(a * s + c) by ring, abs_neg]; linarith
      · rw [show -b * s - d * 1 = -(b * s + d) by ring, abs_neg]; linarith
      · linarith
      · norm_num
    · intro i l hl
      fin_cases i <;> fin_cases l
      · exact absurd (by decide : (0 : Fin 4) ∈ A 0) hl
      · exact absurd (by decide : (1 : Fin 4) ∈ A 0) hl
      · exact absurd (by decide : (2 : Fin 4) ∈ A 0) hl
      · dsimp [v, mk2, mk4]; norm_num
      · dsimp [v, mk2, mk4]
        rw [show -a * s - c * 1 = -(a * s + c) by ring, abs_neg]
        exact hasc_le
      · dsimp [v, mk2, mk4]
        rw [show -b * s - d * 1 = -(b * s + d) by ring, abs_neg]
        exact hbsd_le
      · dsimp [v, mk2, mk4]
        exact hs_le
      · exact absurd (by decide : (3 : Fin 4) ∈ A 1) hl
  · let uJ : Fin 4 → ℝ := mk4 (-a * (-1 / 2) - c * 1) (-b * (-1 / 2) - d * 1) (-1 / 2) 1
    let MJ : ℝ := max (|uJ 1|) (|uJ 3|)
    have hMJ_ge1 : 1 ≤ MJ := by
      calc (1 : ℝ) = |uJ 3| := by dsimp [uJ, mk4]; norm_num
        _ ≤ MJ := le_max_right _ _
    have hMJ_pos : 0 < MJ := by linarith
    have huJ0 : |uJ 0| ≤ 1 / 2 := by
      dsimp [uJ, mk4]
      rw [abs_le]; constructor <;> linarith
    have huJ2 : |uJ 2| ≤ 1 / 2 := by
      dsimp [uJ, mk4]; norm_num
    have hI_ex : ∃ t : ℝ,
        |-b * 1 - d * t| ≤ max (|-a * 1 - c * t|) (|(1 : ℝ)|) / 2 ∧
        |t| ≤ max (|-a * 1 - c * t|) (|(1 : ℝ)|) / 2 := by
      by_cases hB1 : (1 + b) / 2 < |d|
      · let t : ℝ := if 0 ≤ d then -1 / 2 else 1 / 2
        have hMI_ge1 : 1 ≤ max (|-a * 1 - c * t|) (|(1 : ℝ)|) := by
          calc (1 : ℝ) = |(1 : ℝ)| := by norm_num
            _ ≤ max (|-a * 1 - c * t|) (|(1 : ℝ)|) := le_max_right _ _
        have hd_le1 : |d| ≤ 1 := le_trans hda ha1
        have hb_le_d : b ≤ |d| := by linarith
        have hu1_le : |-b * 1 - d * t| ≤ 1 / 2 := by
          simp only [t]
          split_ifs with hd0
          · have hd_eq : |d| = d := abs_of_nonneg hd0
            rw [abs_le]; constructor <;> linarith
          · push Not at hd0
            have hd_eq : |d| = -d := abs_of_neg hd0
            rw [abs_le]; constructor <;> linarith
        have ht_le : |t| ≤ 1 / 2 := by simp only [t]; split_ifs <;> norm_num
        have hhalf_le : (1 : ℝ) / 2 ≤ max (|-a * 1 - c * t|) (|(1 : ℝ)|) / 2 :=
          div_le_div_of_nonneg_right hMI_ge1 (by norm_num)
        exact ⟨t, le_trans hu1_le hhalf_le, le_trans ht_le hhalf_le⟩
      · push Not at hB1
        have hB2 : (a + b) / 2 < |a * d - b * c| := by
          by_contra hle
          push Not at hle
          exact hcaseA ⟨hB1, hle⟩
        have hd_neg : d < 0 := by
          by_contra hd_nonneg
          push Not at hd_nonneg
          have hd_le : d ≤ (1 + b) / 2 := by rwa [abs_of_nonneg hd_nonneg] at hB1
          have h1 : a * d - b * c ≤ (a + b) / 2 := by nlinarith
          have h2 : -(a + b) / 2 ≤ a * d - b * c := by nlinarith
          have : |a * d - b * c| ≤ (a + b) / 2 := abs_le.mpr ⟨by linarith, h1⟩
          linarith
        let d' : ℝ := -d
        have hd'_pos : 0 < d' := by simp only [d']; linarith
        have h1d'_pos : 0 < 1 + d' := by linarith
        have h1md_ne : 1 - d ≠ 0 := by linarith
        have hdet_gt : (a + b) / 2 < a * d' + b * c := by
          have heq : a * d - b * c = -(a * d' + b * c) := by simp only [d']; ring
          have hnn : 0 ≤ a * d' + b * c := by nlinarith
          rw [heq, abs_neg, abs_of_nonneg hnn] at hB2
          exact hB2
        let t : ℝ := b / (1 + d')
        have ht_nonneg : 0 ≤ t := div_nonneg hb0 h1d'_pos.le
        have hu1_eq : -b * 1 - d * t = -t := by
          have ht' : t = b / (1 - d) := by simp only [t, d']; ring
          rw [ht']
          field_simp [h1md_ne]
          ring
        have hu0_val : |-a * 1 - c * t| = a + c * t := by
          have hnn : 0 ≤ a + c * t := by nlinarith
          rw [show -a * 1 - c * t = -(a + c * t) by ring, abs_neg, abs_of_nonneg hnn]
        have h2t_le : 2 * t ≤ a + c * t := by
          have hct : c * t * (1 + d') = b * c := by
            simp only [t]
            field_simp [h1d'_pos.ne']
          have hmul : 2 * b ≤ (a + c * t) * (1 + d') := by nlinarith
          have : 2 * t = (2 * b) / (1 + d') := by simp only [t]; ring
          rw [this, div_le_iff₀ h1d'_pos]
          linarith
        have hleM : a + c * t ≤ max (|-a * 1 - c * t|) (|(1 : ℝ)|) := by
          rw [← hu0_val]; exact le_max_left _ _
        have ht_le_M : t ≤ max (|-a * 1 - c * t|) (|(1 : ℝ)|) / 2 :=
          le_trans (by linarith [h2t_le] : t ≤ (a + c * t) / 2)
            (div_le_div_of_nonneg_right hleM (by norm_num))
        refine ⟨t, ?_, ?_⟩
        · rw [hu1_eq, abs_neg, abs_of_nonneg ht_nonneg]; exact ht_le_M
        · rw [abs_of_nonneg ht_nonneg]; exact ht_le_M
    obtain ⟨t, huI1, huI3⟩ := hI_ex
    let uI : Fin 4 → ℝ := mk4 (-a * 1 - c * t) (-b * 1 - d * t) 1 t
    let MI : ℝ := max (|uI 0|) (|uI 2|)
    have huI1' : |uI 1| ≤ MI / 2 := huI1
    have huI3' : |uI 3| ≤ MI / 2 := huI3
    have hMI_ge1 : 1 ≤ MI := by
      calc (1 : ℝ) = |uI 2| := by dsimp [uI, mk4]; norm_num
        _ ≤ MI := le_max_right _ _
    have hMI_pos : 0 < MI := by linarith
    let kI : Fin 4 := if |uI 0| ≥ |uI 2| then 0 else 2
    let kJ : Fin 4 := if |uJ 1| ≥ |uJ 3| then 1 else 3
    let A : Fin 2 → Finset (Fin 4) := mk2 {0, 2} {1, 3}
    let k : Fin 2 → Fin 4 := mk2 kI kJ
    let v : Fin 2 → (Fin 4 → ℝ) := mk2 (fun l => uI l / MI) (fun l => uJ l / MJ)
    refine ⟨A, k, v, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · decide
      · decide
      · exact absurd rfl hij
    · intro i
      fin_cases i
      · exact hvec_scaled_ker 1 t MI
      · exact hvec_scaled_ker (-1 / 2) 1 MJ
    · intro i
      fin_cases i
      · change |uI kI / MI| = 1
        rw [abs_div, abs_of_pos hMI_pos, div_eq_one_iff_eq hMI_pos.ne']
        simp only [kI, MI]
        split_ifs with h
        · exact (max_eq_left h).symm
        · push Not at h; exact (max_eq_right h.le).symm
      · change |uJ kJ / MJ| = 1
        rw [abs_div, abs_of_pos hMJ_pos, div_eq_one_iff_eq hMJ_pos.ne']
        simp only [kJ, MJ]
        split_ifs with h
        · exact (max_eq_left h).symm
        · push Not at h; exact (max_eq_right h.le).symm
    · intro i l
      fin_cases i
      · change |uI l / MI| ≤ 1
        rw [abs_div, abs_of_pos hMI_pos, div_le_one hMI_pos]
        fin_cases l
        · exact le_max_left _ _
        · change |uI 1| ≤ MI; linarith [huI1', hMI_ge1]
        · exact le_max_right _ _
        · change |uI 3| ≤ MI; linarith [huI3', hMI_ge1]
      · change |uJ l / MJ| ≤ 1
        rw [abs_div, abs_of_pos hMJ_pos, div_le_one hMJ_pos]
        fin_cases l
        · change |uJ 0| ≤ MJ; linarith [huJ0, hMJ_ge1]
        · exact le_max_left _ _
        · change |uJ 2| ≤ MJ; linarith [huJ2, hMJ_ge1]
        · exact le_max_right _ _
    · intro i l hl
      fin_cases i <;> fin_cases l
      · exact absurd (by decide : (0 : Fin 4) ∈ A 0) hl
      · change |uI 1 / MI| ≤ 1 / 2
        rw [abs_div, abs_of_pos hMI_pos, div_le_iff₀ hMI_pos]
        linarith [huI1']
      · exact absurd (by decide : (2 : Fin 4) ∈ A 0) hl
      · change |uI 3 / MI| ≤ 1 / 2
        rw [abs_div, abs_of_pos hMI_pos, div_le_iff₀ hMI_pos]
        linarith [huI3']
      · change |uJ 0 / MJ| ≤ 1 / 2
        rw [abs_div, abs_of_pos hMJ_pos, div_le_iff₀ hMJ_pos]
        linarith [huJ0, hMJ_ge1]
      · exact absurd (by decide : (1 : Fin 4) ∈ A 1) hl
      · change |uJ 2 / MJ| ≤ 1 / 2
        rw [abs_div, abs_of_pos hMJ_pos, div_le_iff₀ hMJ_pos]
        linarith [huJ2, hMJ_ge1]
      · exact absurd (by decide : (3 : Fin 4) ∈ A 1) hl

private lemma domination_N4_unit_box (a b c d : ℝ)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) (hd : |d| ≤ 1) :
    HasDomination 4 (mk4 (1, 0) (0, 1) (a, b) (c, d)) := by
  have hmax_a : ∀ a' b' c' d' : ℝ,
      |a'| ≤ 1 → |b'| ≤ |a'| → |c'| ≤ |a'| → |d'| ≤ |a'| →
      HasDomination 4 (mk4 (1, 0) (0, 1) (a', b') (c', d')) := by
    intro a' b' c' d' ha' hb' hc' hd'
    let s1 : ℝ := if 0 ≤ a' then 1 else -1
    let s2 : ℝ := if 0 ≤ b' then 1 else -1
    have hs1_abs : |s1| = 1 := by simp only [s1]; split_ifs <;> norm_num
    have hs2_abs : |s2| = 1 := by simp only [s2]; split_ifs <;> norm_num
    have hs1_sq : s1 * s1 = 1 := by simp only [s1]; split_ifs <;> norm_num
    have hs2_sq : s2 * s2 = 1 := by simp only [s2]; split_ifs <;> norm_num
    let a1 := s1 * a'
    let b1 := s2 * b'
    let c1 := s1 * c'
    let d1 := s2 * d'
    let s3 : ℝ := if 0 ≤ c1 then 1 else -1
    have hs3_abs : |s3| = 1 := by simp only [s3]; split_ifs <;> norm_num
    have ha1_eq : a1 = |a'| := by
      simp only [a1, s1]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · push Not at h; rw [neg_one_mul, abs_of_neg h]
    have hb1_eq : b1 = |b'| := by
      simp only [b1, s2]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · push Not at h; rw [neg_one_mul, abs_of_neg h]
    have hc1_eq : s3 * c1 = |c'| := by
      have hsc : s3 * c1 = |c1| := by
        simp only [s3]; split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · push Not at h; rw [neg_one_mul, abs_of_neg h]
      rw [hsc, show |c1| = |c'| by rw [show c1 = s1 * c' from rfl, abs_mul, hs1_abs, one_mul]]
    have hd1_abs : |s3 * d1| = |d'| := by
      rw [abs_mul, hs3_abs, one_mul, show d1 = s2 * d' from rfl, abs_mul, hs2_abs, one_mul]
    have hnorm := domination_N4_normalized a1 b1 (s3 * c1) (s3 * d1)
      (by rw [hb1_eq]; exact abs_nonneg _)
      (by rw [hb1_eq, ha1_eq]; exact hb')
      (by rw [hc1_eq]; exact abs_nonneg _)
      (by rw [hc1_eq, ha1_eq]; exact hc')
      (by rw [hd1_abs, ha1_eq]; exact hd')
      (by rw [ha1_eq]; exact ha')
    refine hasDomination_of_gl2 s1 0 0 s2 (by
      rw [mul_zero, sub_zero]
      exact mul_ne_zero (abs_pos.mp (by linarith)) (abs_pos.mp (by linarith))) ?_
    refine hasDomination_of_perm_sign (Equiv.refl (Fin 4)) (mk4 s1 s2 1 s3) (fun l => by
      fin_cases l <;> dsimp [mk4] <;> simp [hs1_abs, hs2_abs, hs3_abs]) ?_
    convert hnorm using 1
    ext l <;> fin_cases l <;> simp [mk4, a1, b1, c1, d1, hs1_sq, hs2_sq]
  have hmax : max (max |a| |b|) (max |c| |d|) = |a| ∨
      max (max |a| |b|) (max |c| |d|) = |b| ∨
      max (max |a| |b|) (max |c| |d|) = |c| ∨
      max (max |a| |b|) (max |c| |d|) = |d| := by
    rcases max_choice (max |a| |b|) (max |c| |d|) with h1 | h1
    · rcases max_choice |a| |b| with h2 | h2
      · left; rw [h1, h2]
      · right; left; rw [h1, h2]
    · rcases max_choice |c| |d| with h2 | h2
      · right; right; left; rw [h1, h2]
      · right; right; right; rw [h1, h2]
  rcases hmax with hm | hm | hm | hm
  · exact hmax_a a b c d ha
      (by rw [← hm]; exact le_trans (le_max_right _ _) (le_max_left _ _))
      (by rw [← hm]; exact le_trans (le_max_left _ _) (le_max_right _ _))
      (by rw [← hm]; exact le_trans (le_max_right _ _) (le_max_right _ _))
  · refine hasDomination_of_gl2 0 1 1 0 (by norm_num) ?_
    refine hasDomination_of_perm_sign (Equiv.swap (0 : Fin 4) 1) (fun _ => 1) (fun _ => by norm_num) ?_
    have hsub := hmax_a b a d c hb
      (by rw [← hm]; exact le_trans (le_max_left _ _) (le_max_left _ _))
      (by rw [← hm]; exact le_trans (le_max_right _ _) (le_max_right _ _))
      (by rw [← hm]; exact le_trans (le_max_left _ _) (le_max_right _ _))
    convert hsub using 1
    ext l <;> fin_cases l <;> simp [mk4, Equiv.swap_apply_def]
  · refine hasDomination_of_perm_sign (Equiv.swap (2 : Fin 4) 3) (fun _ => 1) (fun _ => by norm_num) ?_
    have hsub := hmax_a c d a b hc
      (by rw [← hm]; exact le_trans (le_max_right _ _) (le_max_right _ _))
      (by rw [← hm]; exact le_trans (le_max_left _ _) (le_max_left _ _))
      (by rw [← hm]; exact le_trans (le_max_right _ _) (le_max_left _ _))
    convert hsub using 1
    ext l <;> fin_cases l <;> simp [mk4, Equiv.swap_apply_def]
  · refine hasDomination_of_gl2 0 1 1 0 (by norm_num) ?_
    refine hasDomination_of_perm_sign ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.swap 2 3))
      (fun _ => 1) (fun _ => by norm_num) ?_
    have hsub := hmax_a d c b a hd
      (by rw [← hm]; exact le_trans (le_max_left _ _) (le_max_right _ _))
      (by rw [← hm]; exact le_trans (le_max_right _ _) (le_max_left _ _))
      (by rw [← hm]; exact le_trans (le_max_left _ _) (le_max_left _ _))
    convert hsub using 1
    ext l <;> fin_cases l <;> simp [mk4, Equiv.swap_apply_def]

private lemma exists_max_det_pair {N : ℕ} (w : Fin N → ℝ × ℝ)
    (hspan : ∃ i j : Fin N, det2 (w i) (w j) ≠ 0) :
    ∃ i₀ i₁ : Fin N, i₀ ≠ i₁ ∧ det2 (w i₀) (w i₁) ≠ 0 ∧
      ∀ i j : Fin N, |det2 (w i) (w j)| ≤ |det2 (w i₀) (w i₁)| := by
  obtain ⟨ia, ib, hab⟩ := hspan
  have hne : (Finset.univ : Finset (Fin N × Fin N)).Nonempty :=
    ⟨(ia, ib), Finset.mem_univ _⟩
  obtain ⟨⟨i₀, i₁⟩, _, hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun p : Fin N × Fin N => |det2 (w p.1) (w p.2)|) hne
  have hpos : 0 < |det2 (w i₀) (w i₁)| :=
    lt_of_lt_of_le (abs_pos.mpr hab) (hmax (ia, ib) (Finset.mem_univ _))
  have hdet_ne : det2 (w i₀) (w i₁) ≠ 0 := abs_pos.mp hpos
  have hne_idx : i₀ ≠ i₁ := by
    intro heq
    subst heq
    apply hdet_ne
    simp only [det2]
    ring
  exact ⟨i₀, i₁, hne_idx, hdet_ne, fun i j => hmax (i, j) (Finset.mem_univ _)⟩

private lemma domination_N4 (w : Fin 4 → ℝ × ℝ)
    (hspan : ∃ i j : Fin 4, det2 (w i) (w j) ≠ 0) :
    HasDomination 4 w := by
  obtain ⟨i₀, i₁, hi01, hdet_ne, hmax⟩ := exists_max_det_pair w hspan
  let σ1 : Equiv.Perm (Fin 4) := Equiv.swap 0 i₀
  let j₁ : Fin 4 := σ1.symm i₁
  have hj1_ne0 : j₁ ≠ 0 := by
    intro h
    apply hi01
    have : i₁ = σ1 0 := by rw [← h]; simp [j₁]
    simpa [σ1] using this.symm
  let σ : Equiv.Perm (Fin 4) := (Equiv.swap (1 : Fin 4) j₁).trans σ1
  have hσ0 : σ 0 = i₀ := by
    simp only [σ, Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) hj1_ne0.symm]
    simp [σ1]
  have hσ1 : σ 1 = i₁ := by
    simp only [σ, Equiv.trans_apply, Equiv.swap_apply_left, j₁, Equiv.apply_symm_apply]
  refine hasDomination_of_perm_sign σ (fun _ => 1) (fun _ => by norm_num) ?_
  let w1 : Fin 4 → ℝ × ℝ := fun l => (1 * (w (σ l)).1, 1 * (w (σ l)).2)
  have hw1_eq : ∀ l, w1 l = w (σ l) := fun l => by simp [w1]
  let Δ : ℝ := det2 (w i₀) (w i₁)
  have hΔ_ne : Δ ≠ 0 := hdet_ne
  have hΔ_pos : 0 < |Δ| := abs_pos.mpr hΔ_ne
  let p := (w i₁).2 / Δ
  let q := -(w i₁).1 / Δ
  let r := -(w i₀).2 / Δ
  let s := (w i₀).1 / Δ
  have hgl_det : p * s - q * r ≠ 0 := by
    have hΔ_exp : (w i₀).1 * (w i₁).2 - (w i₀).2 * (w i₁).1 ≠ 0 := hdet_ne
    have : p * s - q * r = 1 / Δ := by
      simp only [p, q, r, s, Δ, det2]
      field_simp [hΔ_exp]
    rw [this]
    exact one_div_ne_zero hΔ_ne
  refine hasDomination_of_gl2 p q r s hgl_det ?_
  let w2 : Fin 4 → ℝ × ℝ := fun l => (p * (w1 l).1 + q * (w1 l).2, r * (w1 l).1 + s * (w1 l).2)
  have hw2_fst : ∀ l, (w2 l).1 = det2 (w (σ l)) (w i₁) / Δ := by
    intro l
    simp only [w2, hw1_eq, p, q, det2]
    ring
  have hw2_snd : ∀ l, (w2 l).2 = det2 (w i₀) (w (σ l)) / Δ := by
    intro l
    simp only [w2, hw1_eq, r, s, det2]
    ring
  have hw2_0 : w2 0 = (1, 0) := by
    ext
    · rw [hw2_fst, hσ0]; exact div_self hΔ_ne
    · rw [hw2_snd, hσ0]; simp only [det2]; ring
  have hw2_1 : w2 1 = (0, 1) := by
    ext
    · rw [hw2_fst, hσ1]; simp only [det2]; ring
    · rw [hw2_snd, hσ1]; exact div_self hΔ_ne
  have hbound : ∀ l : Fin 4, |(w2 l).1| ≤ 1 ∧ |(w2 l).2| ≤ 1 := by
    intro l
    constructor
    · rw [hw2_fst, abs_div, div_le_one hΔ_pos]
      exact hmax (σ l) i₁
    · rw [hw2_snd, abs_div, div_le_one hΔ_pos]
      exact hmax i₀ (σ l)
  have hsub := domination_N4_unit_box (w2 2).1 (w2 2).2 (w2 3).1 (w2 3).2
    (hbound 2).1 (hbound 2).2 (hbound 3).1 (hbound 3).2
  convert hsub using 1
  ext l <;> fin_cases l
  · exact congrArg Prod.fst hw2_0
  · exact congrArg Prod.fst hw2_1
  · rfl
  · rfl
  · exact congrArg Prod.snd hw2_0
  · exact congrArg Prod.snd hw2_1
  · rfl
  · rfl

private lemma exists_root_le_sum_abs_affine (a b : Fin 4 → ℝ) (ha : ∃ m : Fin 4, a m ≠ 0) (t : ℝ) :
    ∃ m₀ : Fin 4, a m₀ ≠ 0 ∧
      ∑ m : Fin 4, |a m * (-b m₀ / a m₀) + b m| ≤ ∑ m : Fin 4, |a m * t + b m| := by
  let S : Finset (Fin 4) := Finset.univ.filter fun m => a m ≠ 0
  have hS_ne : S.Nonempty := by
    obtain ⟨m, hm⟩ := ha
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩⟩
  let r : Fin 4 → ℝ := fun m => -b m / a m
  have hfactor : ∀ m x, a m ≠ 0 → a m * x + b m = a m * (x - r m) := by
    intro m x ham
    simp only [r]
    field_simp [ham]
    ring
  obtain ⟨m_min, hm_min_mem, hm_min⟩ := Finset.exists_min_image S r hS_ne
  obtain ⟨m_max, hm_max_mem, hm_max⟩ := Finset.exists_max_image S r hS_ne
  have hm_min_ne : a m_min ≠ 0 := (Finset.mem_filter.mp hm_min_mem).2
  have hm_max_ne : a m_max ≠ 0 := (Finset.mem_filter.mp hm_max_mem).2
  by_cases hleft : t ≤ r m_min
  · refine ⟨m_min, hm_min_ne, Finset.sum_le_sum fun m _ => ?_⟩
    by_cases ham : a m = 0
    · simp [ham]
    · have hle : r m_min ≤ r m := hm_min m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, ham⟩)
      rw [hfactor m (r m_min) ham, hfactor m t ham, abs_mul, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_of_nonpos (show r m_min - r m ≤ 0 by linarith),
        abs_of_nonpos (show t - r m ≤ 0 by linarith)]
      linarith
  · by_cases hright : r m_max ≤ t
    · refine ⟨m_max, hm_max_ne, Finset.sum_le_sum fun m _ => ?_⟩
      by_cases ham : a m = 0
      · simp [ham]
      · have hle : r m ≤ r m_max := hm_max m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, ham⟩)
        rw [hfactor m (r m_max) ham, hfactor m t ham, abs_mul, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_of_nonneg (show 0 ≤ r m_max - r m by linarith),
          abs_of_nonneg (show 0 ≤ t - r m by linarith)]
        linarith
    · push Not at hleft hright
      let S_le : Finset (Fin 4) := S.filter fun m => r m ≤ t
      let S_ge : Finset (Fin 4) := S.filter fun m => t ≤ r m
      have hSle_ne : S_le.Nonempty := ⟨m_min, Finset.mem_filter.mpr ⟨hm_min_mem, hleft.le⟩⟩
      have hSge_ne : S_ge.Nonempty := ⟨m_max, Finset.mem_filter.mpr ⟨hm_max_mem, hright.le⟩⟩
      obtain ⟨m₁, hm₁_mem, hm₁_max⟩ := Finset.exists_max_image S_le r hSle_ne
      obtain ⟨m₂, hm₂_mem, hm₂_min⟩ := Finset.exists_min_image S_ge r hSge_ne
      have hm₁_S : m₁ ∈ S := (Finset.mem_filter.mp hm₁_mem).1
      have hm₁_le : r m₁ ≤ t := (Finset.mem_filter.mp hm₁_mem).2
      have hm₂_S : m₂ ∈ S := (Finset.mem_filter.mp hm₂_mem).1
      have hm₂_ge : t ≤ r m₂ := (Finset.mem_filter.mp hm₂_mem).2
      have hm₁_ne : a m₁ ≠ 0 := (Finset.mem_filter.mp hm₁_S).2
      have hm₂_ne : a m₂ ≠ 0 := (Finset.mem_filter.mp hm₂_S).2
      by_cases heq : r m₁ = r m₂
      · have ht_eq : t = r m₁ := by linarith
        exact ⟨m₁, hm₁_ne, by rw [ht_eq]⟩
      · have hlt : r m₁ < r m₂ := lt_of_le_of_ne (le_trans hm₁_le hm₂_ge) heq
        let θ : ℝ := (t - r m₁) / (r m₂ - r m₁)
        have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
        have hθ1 : θ ≤ 1 := by
          rw [div_le_one (by linarith)]
          linarith
        have ht_comb : t = (1 - θ) * r m₁ + θ * r m₂ := by
          simp only [θ]
          field_simp [(sub_pos.mpr hlt).ne']
          ring
        have hterm : ∀ m : Fin 4,
            |a m * t + b m| =
              (1 - θ) * |a m * r m₁ + b m| + θ * |a m * r m₂ + b m| := by
          intro m
          by_cases ham : a m = 0
          · simp only [ham, zero_mul, zero_add]; ring
          · have hmS : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ m, ham⟩
            rw [hfactor m t ham, hfactor m (r m₁) ham, hfactor m (r m₂) ham,
              abs_mul, abs_mul, abs_mul]
            rcases le_or_gt (r m) t with hrm | hrm
            · have hle1 : r m ≤ r m₁ := hm₁_max m (Finset.mem_filter.mpr ⟨hmS, hrm⟩)
              rw [abs_of_nonneg (show 0 ≤ t - r m by linarith),
                abs_of_nonneg (show 0 ≤ r m₁ - r m by linarith),
                abs_of_nonneg (show 0 ≤ r m₂ - r m by linarith), ht_comb]
              ring
            · have hge2 : r m₂ ≤ r m := hm₂_min m (Finset.mem_filter.mpr ⟨hmS, hrm.le⟩)
              rw [abs_of_nonpos (show t - r m ≤ 0 by linarith),
                abs_of_nonpos (show r m₁ - r m ≤ 0 by linarith),
                abs_of_nonpos (show r m₂ - r m ≤ 0 by linarith), ht_comb]
              ring
        have hsum_eq : ∑ m : Fin 4, |a m * t + b m| =
            (1 - θ) * (∑ m : Fin 4, |a m * r m₁ + b m|) +
            θ * (∑ m : Fin 4, |a m * r m₂ + b m|) := by
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
        rcases le_total (∑ m : Fin 4, |a m * r m₁ + b m|) (∑ m : Fin 4, |a m * r m₂ + b m|) with
          h12 | h21
        · refine ⟨m₁, hm₁_ne, ?_⟩
          rw [hsum_eq]
          nlinarith
        · refine ⟨m₂, hm₂_ne, ?_⟩
          rw [hsum_eq]
          nlinarith

private lemma mem_half_zonotope_of_normals (p : Fin 4 → ℝ × ℝ) (x : ℝ × ℝ)
    (hp0 : p 0 = (1, 0)) (hp1 : p 1 = (0, 1))
    (hnorm : ∀ m₀ : Fin 4, 2 * |det2 (p m₀) x| ≤ ∑ m : Fin 4, |det2 (p m₀) (p m)|) :
    ∃ c : Fin 4 → ℝ, (∀ m, |c m| ≤ 1 / 2) ∧
      (∑ m : Fin 4, c m * (p m).1 = x.1) ∧ (∑ m : Fin 4, c m * (p m).2 = x.2) := by
  by_cases hx0 : x = (0, 0)
  · exact ⟨0, fun _ => by norm_num, by simp [hx0], by simp [hx0]⟩
  let f : (Fin 4 → ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun c => (∑ m : Fin 4, c m * (p m).1, ∑ m : Fin 4, c m * (p m).2)
      map_add' := fun c1 c2 => by
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  let B : Set (Fin 4 → ℝ) := Set.pi Set.univ fun _ => Set.Icc (-1 / 2 : ℝ) (1 / 2)
  let K : Set (ℝ × ℝ) := f '' B
  have hB_conv : Convex ℝ B := convex_pi fun _ _ => convex_Icc _ _
  have hB_comp : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  have hK_conv : Convex ℝ K := hB_conv.linear_image f
  have hK_closed : IsClosed K :=
    (hB_comp.image (LinearMap.continuous_of_finiteDimensional f)).isClosed
  by_contra hnot
  have hx_not_mem : x ∉ K := by
    intro hxK
    obtain ⟨c, hcB, hfc⟩ := hxK
    apply hnot
    refine ⟨c, fun m => ?_, ?_, ?_⟩
    · have hm := hcB m (Set.mem_univ m)
      exact abs_le.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩
    · exact congrArg Prod.fst hfc
    · exact congrArg Prod.snd hfc
  obtain ⟨L₀, t₀, hL₀x, ht₀K⟩ := geometric_hahn_banach_point_closed hK_conv hK_closed hx_not_mem
  let L : (ℝ × ℝ) →L[ℝ] ℝ := -L₀
  let t : ℝ := -t₀
  have hLt : ∀ y ∈ K, L y < t := fun y hy => by
    simp only [L, t, FunLike.coe_neg, Pi.neg_apply]
    linarith [ht₀K y hy]
  have htLx : t < L x := by
    simp only [L, t, FunLike.coe_neg, Pi.neg_apply]
    linarith [hL₀x]
  let u : ℝ × ℝ := (L (1, 0), L (0, 1))
  have hL_eq : ∀ q : ℝ × ℝ, L q = u.1 * q.1 + u.2 * q.2 := by
    intro q
    have hq : q = q.1 • ((1 : ℝ), (0 : ℝ)) + q.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hq]
    rw [map_add, map_smul, map_smul]
    simp [u, mul_comm]
  let c_opt : Fin 4 → ℝ := fun m => if 0 ≤ L (p m) then 1 / 2 else -1 / 2
  have hc_opt_mem : c_opt ∈ B := by
    intro m _
    simp only [c_opt, Set.mem_Icc]
    split_ifs <;> constructor <;> norm_num
  have hL_opt : L (f c_opt) = (1 / 2) * ∑ m : Fin 4, |L (p m)| := by
    have hfc : f c_opt = ∑ m : Fin 4, c_opt m • p m := by
      ext
      · simp [f, Prod.fst_sum]
      · simp [f, Prod.snd_sum]
    rw [hfc, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, smul_eq_mul]
    simp only [c_opt]
    split_ifs with h
    · rw [abs_of_nonneg h]
    · push Not at h
      rw [abs_of_neg h]
      ring
  have hstrict : (1 / 2) * ∑ m : Fin 4, |L (p m)| < L x := by
    rw [← hL_opt]
    exact lt_trans (hLt (f c_opt) ⟨c_opt, hc_opt_mem, rfl⟩) htLx
  let s : ℝ := L x
  have hs_pos : 0 < s := by
    have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ m : Fin 4, |L (p m)| :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    linarith
  let u' : ℝ × ℝ := (u.1 / s, u.2 / s)
  have hu'x : u'.1 * x.1 + u'.2 * x.2 = 1 := by
    have hs_eq : u.1 * x.1 + u.2 * x.2 = s := (hL_eq x).symm
    simp only [u']
    field_simp [hs_pos.ne']
    linarith
  have hsum_u' : ∑ m : Fin 4, |u'.1 * (p m).1 + u'.2 * (p m).2| < 2 := by
    have heq : ∑ m : Fin 4, |u'.1 * (p m).1 + u'.2 * (p m).2| =
        (∑ m : Fin 4, |L (p m)|) / s := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hL_eq (p m), ← abs_of_pos hs_pos, ← abs_div]
      congr 1
      simp only [u']
      ring
    rw [heq, div_lt_iff₀ hs_pos]
    linarith
  let a : Fin 4 → ℝ := fun m => det2 x (p m)
  let b : Fin 4 → ℝ := fun m => u'.1 * (p m).1 + u'.2 * (p m).2
  have ha_ne : ∃ m : Fin 4, a m ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 := hall 0
    have h1 := hall 1
    simp only [a, hp0, hp1, det2, mul_zero, mul_one, zero_sub, sub_zero, neg_eq_zero] at h0 h1
    apply hx0
    ext
    · exact h1
    · exact h0
  obtain ⟨m₀, ham₀, hmin⟩ := exists_root_le_sum_abs_affine a b ha_ne 0
  simp only [mul_zero, zero_add] at hmin
  let t₀ : ℝ := -b m₀ / a m₀
  let v : ℝ × ℝ := (u'.1 - t₀ * x.2, u'.2 + t₀ * x.1)
  have hv_dot : ∀ m : Fin 4, v.1 * (p m).1 + v.2 * (p m).2 = a m * t₀ + b m := by
    intro m
    simp only [v, a, b, det2]
    ring
  have hv_m₀ : v.1 * (p m₀).1 + v.2 * (p m₀).2 = 0 := by
    rw [hv_dot m₀]
    simp only [t₀]
    field_simp [ham₀]
    ring
  have hv_x : v.1 * x.1 + v.2 * x.2 = 1 := by
    calc v.1 * x.1 + v.2 * x.2 = u'.1 * x.1 + u'.2 * x.2 := by simp only [v]; ring
      _ = 1 := hu'x
  have hpm₀_ne : p m₀ ≠ (0, 0) := by
    intro h0
    apply ham₀
    simp [a, h0, det2]
  have hκ_ex : ∃ κ : ℝ, v.1 = -κ * (p m₀).2 ∧ v.2 = κ * (p m₀).1 := by
    by_cases hp1_ne : (p m₀).1 ≠ 0
    · refine ⟨v.2 / (p m₀).1, ?_, ?_⟩
      · field_simp [hp1_ne]; linarith
      · field_simp [hp1_ne]
    · push Not at hp1_ne
      have hp2_ne : (p m₀).2 ≠ 0 := by
        intro h2
        apply hpm₀_ne
        ext <;> assumption
      refine ⟨-v.1 / (p m₀).2, ?_, ?_⟩
      · field_simp [hp2_ne]
      · rw [hp1_ne, mul_zero]
        rw [hp1_ne, mul_zero, zero_add] at hv_m₀
        exact (mul_eq_zero.mp hv_m₀).resolve_right hp2_ne
  obtain ⟨κ, hκ1, hκ2⟩ := hκ_ex
  have hv_det : ∀ q : ℝ × ℝ, v.1 * q.1 + v.2 * q.2 = κ * det2 (p m₀) q := by
    intro q
    rw [hκ1, hκ2]
    simp only [det2]
    ring
  have hκx : |κ| * |det2 (p m₀) x| = 1 := by
    rw [← abs_mul, ← hv_det x, hv_x, abs_one]
  have hκ_pos : 0 < |κ| := by
    by_contra h0
    push Not at h0
    have : |κ| = 0 := le_antisymm h0 (abs_nonneg _)
    rw [this, zero_mul] at hκx
    norm_num at hκx
  have hsum_det : |κ| * ∑ m : Fin 4, |det2 (p m₀) (p m)| < 2 := by
    calc |κ| * ∑ m : Fin 4, |det2 (p m₀) (p m)|
        = ∑ m : Fin 4, |κ * det2 (p m₀) (p m)| := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => (abs_mul _ _).symm
      _ = ∑ m : Fin 4, |a m * t₀ + b m| := by
            refine Finset.sum_congr rfl fun m _ => by rw [← hv_det (p m), hv_dot m]
      _ ≤ ∑ m : Fin 4, |b m| := hmin
      _ < 2 := hsum_u'
  have hcontra : |κ| * (2 * |det2 (p m₀) x|) ≤ |κ| * ∑ m : Fin 4, |det2 (p m₀) (p m)| :=
    mul_le_mul_of_nonneg_left (hnorm m₀) hκ_pos.le
  linarith

private lemma exists_half_zonotope_of_three (u : Fin 3 → ℝ × ℝ)
    (hu : ∀ i, |(u i).1| ≤ 1 ∧ |(u i).2| ≤ 1) :
    ∃ i : Fin 3, ∃ c : Fin 4 → ℝ, (∀ m, |c m| ≤ 1 / 2) ∧
      let j : Fin 3 := if i = 0 then 1 else 0
      let k : Fin 3 := if i = 2 then 1 else 2
      (c 0 * 1 + c 1 * 0 + c 2 * (u j).1 + c 3 * (u k).1 = (u i).1) ∧
      (c 0 * 0 + c 1 * 1 + c 2 * (u j).2 + c 3 * (u k).2 = (u i).2) := by
  by_cases hcoll : det2 (u 0) (u 1) = 0 ∧ det2 (u 0) (u 2) = 0 ∧ det2 (u 1) (u 2) = 0
  · obtain ⟨h01, h02, h12⟩ := hcoll
    have hall_det : ∀ a b : Fin 3, det2 (u a) (u b) = 0 := by
      intro a b
      fin_cases a <;> fin_cases b <;> dsimp [det2] at h01 h02 h12 ⊢ <;> linarith
    have hne : (Finset.univ : Finset (Fin 3)).Nonempty := ⟨0, Finset.mem_univ 0⟩
    obtain ⟨i, _, hi_min⟩ := Finset.exists_min_image Finset.univ (fun l => |(u l).1| + |(u l).2|) hne
    let j : Fin 3 := if i = 0 then 1 else 0
    let k : Fin 3 := if i = 2 then 1 else 2
    by_cases hui0 : u i = (0, 0)
    · exact ⟨i, 0, fun _ => by norm_num, by simp [hui0], by simp [hui0]⟩
    · have hscale : ∀ q : ℝ × ℝ, det2 (u i) q = 0 →
          |(u i).1| + |(u i).2| ≤ |q.1| + |q.2| →
          ∃ α : ℝ, |α| ≤ 1 / 2 ∧ α * q.1 = (1 / 2) * (u i).1 ∧ α * q.2 = (1 / 2) * (u i).2 := by
        intro q hdet hle
        by_cases hx : (u i).1 ≠ 0
        · have hq2 : q.2 = (q.1 / (u i).1) * (u i).2 := by
            simp only [det2] at hdet
            field_simp [hx]
            linarith
          have hnorm_q : |q.1| + |q.2| = |q.1 / (u i).1| * (|(u i).1| + |(u i).2|) := by
            rw [hq2, abs_mul, mul_add, abs_div, div_mul_cancel₀ _ (abs_ne_zero.mpr hx)]
          have hui_pos : 0 < |(u i).1| + |(u i).2| := by
            have := abs_pos.mpr hx
            have := abs_nonneg (u i).2
            linarith
          have hrat_ge1 : 1 ≤ |q.1 / (u i).1| := by nlinarith
          have hq1_ne : q.1 ≠ 0 := by
            intro h0
            rw [h0, zero_div, abs_zero] at hrat_ge1
            linarith
          refine ⟨(1 / 2) * ((u i).1 / q.1), ?_, ?_, ?_⟩
          · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_div]
            rw [abs_div] at hrat_ge1
            have hle_inv : |(u i).1| / |q.1| ≤ 1 := by
              rw [div_le_one (abs_pos.mpr hq1_ne)]
              exact (one_le_div (abs_pos.mpr hx)).mp hrat_ge1
            linarith
          · field_simp [hq1_ne]
          · rw [hq2]; field_simp [hx, hq1_ne]
        · push Not at hx
          have hy : (u i).2 ≠ 0 := by
            intro h0; apply hui0; ext <;> assumption
          have hq1 : q.1 = 0 := by
            simp only [det2, hx, zero_mul, zero_sub, neg_eq_zero] at hdet
            exact (mul_eq_zero.mp hdet).resolve_left hy
          have hle_y : |(u i).2| ≤ |q.2| := by simpa [hx, hq1] using hle
          have hq2_ne : q.2 ≠ 0 := abs_pos.mp (lt_of_lt_of_le (abs_pos.mpr hy) hle_y)
          refine ⟨(1 / 2) * ((u i).2 / q.2), ?_, ?_, ?_⟩
          · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_div]
            have : |(u i).2| / |q.2| ≤ 1 := (div_le_one (abs_pos.mpr hq2_ne)).mpr hle_y
            linarith
          · simp [hx, hq1]
          · field_simp [hq2_ne]
      obtain ⟨αj, hαj, hαj1, hαj2⟩ := hscale (u j) (hall_det i j) (hi_min j (Finset.mem_univ j))
      obtain ⟨αk, hαk, hαk1, hαk2⟩ := hscale (u k) (hall_det i k) (hi_min k (Finset.mem_univ k))
      refine ⟨i, mk4 0 0 αj αk, fun m => by
        fin_cases m <;> dsimp [mk4]
        · norm_num
        · norm_num
        · exact hαj
        · exact hαk, ?_, ?_⟩
      · dsimp [mk4]; linarith
      · dsimp [mk4]; linarith
  · have hne0 : 0 < |det2 (u 0) (u 1)| ∨ 0 < |det2 (u 0) (u 2)| ∨ 0 < |det2 (u 1) (u 2)| := by
      by_contra h
      push Not at h
      apply hcoll
      exact ⟨abs_nonpos_iff.mp h.1, abs_nonpos_iff.mp h.2.1, abs_nonpos_iff.mp h.2.2⟩
    have hmax_choice : ∃ i : Fin 3,
        let j : Fin 3 := if i = 0 then 1 else 0
        let k : Fin 3 := if i = 2 then 1 else 2
        0 < |det2 (u j) (u k)| ∧
        |det2 (u i) (u j)| ≤ |det2 (u j) (u k)| ∧
        |det2 (u i) (u k)| ≤ |det2 (u j) (u k)| := by
      set d01 := |det2 (u 0) (u 1)|
      set d02 := |det2 (u 0) (u 2)|
      set d12 := |det2 (u 1) (u 2)|
      have hsym : ∀ a b : Fin 3, |det2 (u a) (u b)| = |det2 (u b) (u a)| := by
        intro a b; rw [show det2 (u a) (u b) = -det2 (u b) (u a) by simp [det2]; ring, abs_neg]
      by_cases h1 : d01 ≤ d12 ∧ d02 ≤ d12
      · refine ⟨0, ?_, ?_, ?_⟩
        · simp only [ite_true, show (0 : Fin 3) ≠ 2 by decide, ite_false]
          rcases hne0 with h | h | h <;> linarith
        · simp only [ite_true, show (0 : Fin 3) ≠ 2 by decide, ite_false]; exact h1.1
        · simp only [ite_true, show (0 : Fin 3) ≠ 2 by decide, ite_false]; exact h1.2
      · by_cases h2 : d01 ≤ d02 ∧ d12 ≤ d02
        · refine ⟨1, ?_, ?_, ?_⟩
          · simp only [show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide, ite_false]
            rcases hne0 with h | h | h <;> linarith
          · simp only [show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide, ite_false]
            rw [hsym 1 0]; exact h2.1
          · simp only [show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide, ite_false]
            exact h2.2
        · have h01_gt_02 : d02 ≤ d01 := by
            by_contra hc; push Not at hc
            by_cases hc2 : d12 ≤ d02
            · exact h2 ⟨hc.le, hc2⟩
            · push Not at hc2; exact h1 ⟨by linarith, hc2.le⟩
          have h01_gt_12 : d12 ≤ d01 := by
            by_contra hc; push Not at hc
            by_cases hc2 : d02 ≤ d12
            · exact h1 ⟨hc.le, hc2⟩
            · push Not at hc2; exact h2 ⟨by linarith, hc2.le⟩
          refine ⟨2, ?_, ?_, ?_⟩
          · simp only [show (2 : Fin 3) ≠ 0 by decide, ite_false, ite_true]
            rcases hne0 with h | h | h <;> linarith
          · simp only [show (2 : Fin 3) ≠ 0 by decide, ite_false, ite_true]
            rw [hsym 2 0]; exact h01_gt_02
          · simp only [show (2 : Fin 3) ≠ 0 by decide, ite_false, ite_true]
            rw [hsym 2 1]; exact h01_gt_12
    obtain ⟨i, hjk_pos0, hij_le0, hik_le0⟩ := hmax_choice
    set j : Fin 3 := if i = 0 then 1 else 0
    set k : Fin 3 := if i = 2 then 1 else 2
    have hjk_pos : 0 < |det2 (u j) (u k)| := hjk_pos0
    have hij_le : |det2 (u i) (u j)| ≤ |det2 (u j) (u k)| := hij_le0
    have hik_le : |det2 (u i) (u k)| ≤ |det2 (u j) (u k)| := hik_le0
    let p : Fin 4 → ℝ × ℝ := mk4 (1, 0) (0, 1) (u j) (u k)
    have hdet_box : ∀ a b : Fin 3, |det2 (u a) (u b)| ≤ |(u a).1| + |(u a).2| := by
      intro a b
      calc |det2 (u a) (u b)|
          = |(u a).1 * (u b).2 - (u a).2 * (u b).1| := rfl
        _ ≤ |(u a).1 * (u b).2| + |(u a).2 * (u b).1| := abs_sub _ _
        _ = |(u a).1| * |(u b).2| + |(u a).2| * |(u b).1| := by rw [abs_mul, abs_mul]
        _ ≤ |(u a).1| * 1 + |(u a).2| * 1 := by
              gcongr
              · exact (hu b).2
              · exact (hu b).1
        _ = |(u a).1| + |(u a).2| := by ring
    have hnorm : ∀ m₀ : Fin 4, 2 * |det2 (p m₀) (u i)| ≤ ∑ m : Fin 4, |det2 (p m₀) (p m)| := by
      intro m₀
      rw [Fin.sum_univ_four]
      fin_cases m₀
      · dsimp [p, mk4, det2]
        simp only [one_mul, zero_mul, sub_zero, abs_zero, abs_one, zero_add]
        by_contra hlt
        push Not at hlt
        have hy_sum : |(u j).2| + |(u k).2| < |(u i).2| := by linarith [(hu i).2]
        have hid : (u i).2 * det2 (u j) (u k) =
            (u j).2 * det2 (u i) (u k) - (u k).2 * det2 (u i) (u j) := by
          simp only [det2]; ring
        have hle1 : |(u i).2| * |det2 (u j) (u k)| ≤
            (|(u j).2| + |(u k).2|) * |det2 (u j) (u k)| := by
          calc |(u i).2| * |det2 (u j) (u k)|
              = |(u i).2 * det2 (u j) (u k)| := (abs_mul _ _).symm
            _ = |(u j).2 * det2 (u i) (u k) - (u k).2 * det2 (u i) (u j)| := by rw [hid]
            _ ≤ |(u j).2 * det2 (u i) (u k)| + |(u k).2 * det2 (u i) (u j)| := abs_sub _ _
            _ = |(u j).2| * |det2 (u i) (u k)| + |(u k).2| * |det2 (u i) (u j)| := by
                  rw [abs_mul, abs_mul]
            _ ≤ |(u j).2| * |det2 (u j) (u k)| + |(u k).2| * |det2 (u j) (u k)| := by
                  gcongr
            _ = (|(u j).2| + |(u k).2|) * |det2 (u j) (u k)| := by ring
        nlinarith
      · dsimp [p, mk4, det2]
        simp only [one_mul, zero_mul, zero_sub, sub_zero, abs_neg, abs_zero, abs_one, add_zero]
        by_contra hlt
        push Not at hlt
        have hx_sum : |(u j).1| + |(u k).1| < |(u i).1| := by linarith [(hu i).1]
        have hid : (u i).1 * det2 (u j) (u k) =
            (u j).1 * det2 (u i) (u k) - (u k).1 * det2 (u i) (u j) := by
          simp only [det2]; ring
        have hle1 : |(u i).1| * |det2 (u j) (u k)| ≤
            (|(u j).1| + |(u k).1|) * |det2 (u j) (u k)| := by
          calc |(u i).1| * |det2 (u j) (u k)|
              = |(u i).1 * det2 (u j) (u k)| := (abs_mul _ _).symm
            _ = |(u j).1 * det2 (u i) (u k) - (u k).1 * det2 (u i) (u j)| := by rw [hid]
            _ ≤ |(u j).1 * det2 (u i) (u k)| + |(u k).1 * det2 (u i) (u j)| := abs_sub _ _
            _ = |(u j).1| * |det2 (u i) (u k)| + |(u k).1| * |det2 (u i) (u j)| := by
                  rw [abs_mul, abs_mul]
            _ ≤ |(u j).1| * |det2 (u j) (u k)| + |(u k).1| * |det2 (u j) (u k)| := by
                  gcongr
            _ = (|(u j).1| + |(u k).1|) * |det2 (u j) (u k)| := by ring
        nlinarith
      · dsimp [p, mk4]
        have h0 : |det2 (u j) (1, 0)| = |(u j).2| := by simp [det2]
        have h1 : |det2 (u j) (0, 1)| = |(u j).1| := by simp [det2]
        have h2 : |det2 (u j) (u j)| = 0 := by simp [det2, mul_comm]
        have hji : |det2 (u j) (u i)| = |det2 (u i) (u j)| := by
          rw [show det2 (u j) (u i) = -det2 (u i) (u j) by simp [det2]; ring, abs_neg]
        rw [h0, h1, h2, hji]
        have hbox := hdet_box j i
        rw [hji] at hbox
        linarith
      · dsimp [p, mk4]
        have h0 : |det2 (u k) (1, 0)| = |(u k).2| := by simp [det2]
        have h1 : |det2 (u k) (0, 1)| = |(u k).1| := by simp [det2]
        have h3 : |det2 (u k) (u k)| = 0 := by simp [det2, mul_comm]
        have hki : |det2 (u k) (u i)| = |det2 (u i) (u k)| := by
          rw [show det2 (u k) (u i) = -det2 (u i) (u k) by simp [det2]; ring, abs_neg]
        have hkj : |det2 (u k) (u j)| = |det2 (u j) (u k)| := by
          rw [show det2 (u k) (u j) = -det2 (u j) (u k) by simp [det2]; ring, abs_neg]
        rw [h0, h1, h3, hki, hkj]
        have hbox := hdet_box k i
        rw [hki] at hbox
        linarith
    obtain ⟨c, hc, hsum1, hsum2⟩ := mem_half_zonotope_of_normals p (u i) rfl rfl hnorm
    refine ⟨i, c, hc, ?_, ?_⟩
    · rw [Fin.sum_univ_four] at hsum1
      simpa [p, mk4] using hsum1
    · rw [Fin.sum_univ_four] at hsum2
      simpa [p, mk4] using hsum2

private lemma domination_ge3 :
    ∀ (N : ℕ), 3 ≤ N → ∀ (w : Fin N → ℝ × ℝ),
      (∃ i j : Fin N, det2 (w i) (w j) ≠ 0) → HasDomination N w := by
  intro N
  induction N with
  | zero => intro h; omega
  | succ n ih =>
    intro h3 w hspan
    by_cases hn3 : n + 1 = 3
    · have : n = 2 := by omega
      subst this
      exact domination_N3 w hspan
    · by_cases hn4 : n + 1 = 4
      · have : n = 3 := by omega
        subst this
        exact domination_N4 w hspan
      · have hn5 : 5 ≤ n + 1 := by omega
        obtain ⟨i₀, i₁, hi01, hdet_ne, hmax⟩ := exists_max_det_pair w hspan
        let S : Finset (Fin (n + 1)) := (Finset.univ.erase i₀).erase i₁
        have hS_card : 3 ≤ S.card := by
          have h1 : (Finset.univ.erase i₀ : Finset (Fin (n + 1))).card = n := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
            omega
          have hi1_mem : i₁ ∈ (Finset.univ.erase i₀ : Finset (Fin (n + 1))) :=
            Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i₁⟩
          have h2 : S.card = n - 1 := by
            rw [Finset.card_erase_of_mem hi1_mem, h1]
          omega
        obtain ⟨l₀, hl₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        have hS1_card : 2 ≤ (S.erase l₀).card := by
          rw [Finset.card_erase_of_mem hl₀]; omega
        obtain ⟨l₁, hl₁⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase l₀).card)
        have hS2_card : 1 ≤ ((S.erase l₀).erase l₁).card := by
          rw [Finset.card_erase_of_mem hl₁]; omega
        obtain ⟨l₂, hl₂⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase l₀).erase l₁).card)
        have hl₁_ne : l₁ ≠ l₀ := (Finset.mem_erase.mp hl₁).1
        have hl₁_S : l₁ ∈ S := (Finset.mem_erase.mp hl₁).2
        have hl₂_ne1 : l₂ ≠ l₁ := (Finset.mem_erase.mp hl₂).1
        have hl₂_ne0 : l₂ ≠ l₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hl₂).2).1
        have hl₂_S : l₂ ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hl₂).2).2
        let L : Fin 3 → Fin (n + 1) := mk3 l₀ l₁ l₂
        have hL_inj : Function.Injective L := by
          intro a b hab
          fin_cases a <;> fin_cases b <;> dsimp [L, mk3] at hab ⊢
          · exact absurd hab.symm hl₁_ne
          · exact absurd hab.symm hl₂_ne0
          · exact absurd hab hl₁_ne
          · exact absurd hab.symm hl₂_ne1
          · exact absurd hab hl₂_ne0
          · exact absurd hab hl₂_ne1
        have hL_S : ∀ t : Fin 3, L t ∈ S := by
          intro t; fin_cases t <;> assumption
        have hL_ne0 : ∀ t : Fin 3, L t ≠ i₀ := fun t =>
          (Finset.mem_erase.mp (Finset.mem_erase.mp (hL_S t)).2).1
        have hL_ne1 : ∀ t : Fin 3, L t ≠ i₁ := fun t =>
          (Finset.mem_erase.mp (hL_S t)).1
        let Δ : ℝ := det2 (w i₀) (w i₁)
        have hΔ_pos : 0 < |Δ| := abs_pos.mpr hdet_ne
        let u : Fin 3 → ℝ × ℝ := fun t =>
          (det2 (w (L t)) (w i₁) / Δ, det2 (w i₀) (w (L t)) / Δ)
        have hu_box : ∀ t : Fin 3, |(u t).1| ≤ 1 ∧ |(u t).2| ≤ 1 := by
          intro t
          constructor
          · simp only [u]; rw [abs_div, div_le_one hΔ_pos]; exact hmax (L t) i₁
          · simp only [u]; rw [abs_div, div_le_one hΔ_pos]; exact hmax i₀ (L t)
        obtain ⟨ti, c, hc_le, hcomb1, hcomb2⟩ := exists_half_zonotope_of_three u hu_box
        let tj : Fin 3 := if ti = 0 then 1 else 0
        let tk : Fin 3 := if ti = 2 then 1 else 2
        have ht_ne_ij : ti ≠ tj := by fin_cases ti <;> decide
        have ht_ne_ik : ti ≠ tk := by fin_cases ti <;> decide
        have ht_ne_jk : tj ≠ tk := by fin_cases ti <;> decide
        have hΔ_exp : (w i₀).1 * (w i₁).2 - (w i₀).2 * (w i₁).1 ≠ 0 := hdet_ne
        have hrecon : ∀ p : ℝ × ℝ,
            ((det2 p (w i₁) / Δ) * (w i₀).1 + (det2 (w i₀) p / Δ) * (w i₁).1 = p.1) ∧
            ((det2 p (w i₁) / Δ) * (w i₀).2 + (det2 (w i₀) p / Δ) * (w i₁).2 = p.2) := by
          intro p
          constructor <;>
            (simp only [Δ, det2];
             rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hΔ_exp];
             ring)
        have hw_rel1 : (w (L ti)).1 = c 0 * (w i₀).1 + c 1 * (w i₁).1 +
            c 2 * (w (L tj)).1 + c 3 * (w (L tk)).1 := by
          have h1 := (hrecon (w (L ti))).1
          have h2 := (hrecon (w (L tj))).1
          have h3 := (hrecon (w (L tk))).1
          simp only [u] at hcomb1 hcomb2
          calc (w (L ti)).1
              = (det2 (w (L ti)) (w i₁) / Δ) * (w i₀).1 + (det2 (w i₀) (w (L ti)) / Δ) * (w i₁).1 :=
                h1.symm
            _ = (c 0 * 1 + c 1 * 0 + c 2 * (det2 (w (L tj)) (w i₁) / Δ) +
                  c 3 * (det2 (w (L tk)) (w i₁) / Δ)) * (w i₀).1 +
                (c 0 * 0 + c 1 * 1 + c 2 * (det2 (w i₀) (w (L tj)) / Δ) +
                  c 3 * (det2 (w i₀) (w (L tk)) / Δ)) * (w i₁).1 := by
                rw [hcomb1, hcomb2]
            _ = c 0 * (w i₀).1 + c 1 * (w i₁).1 +
                c 2 * ((det2 (w (L tj)) (w i₁) / Δ) * (w i₀).1 +
                  (det2 (w i₀) (w (L tj)) / Δ) * (w i₁).1) +
                c 3 * ((det2 (w (L tk)) (w i₁) / Δ) * (w i₀).1 +
                  (det2 (w i₀) (w (L tk)) / Δ) * (w i₁).1) := by ring
            _ = c 0 * (w i₀).1 + c 1 * (w i₁).1 + c 2 * (w (L tj)).1 + c 3 * (w (L tk)).1 := by
                rw [h2, h3]
        have hw_rel2 : (w (L ti)).2 = c 0 * (w i₀).2 + c 1 * (w i₁).2 +
            c 2 * (w (L tj)).2 + c 3 * (w (L tk)).2 := by
          have h1 := (hrecon (w (L ti))).2
          have h2 := (hrecon (w (L tj))).2
          have h3 := (hrecon (w (L tk))).2
          simp only [u] at hcomb1 hcomb2
          calc (w (L ti)).2
              = (det2 (w (L ti)) (w i₁) / Δ) * (w i₀).2 + (det2 (w i₀) (w (L ti)) / Δ) * (w i₁).2 :=
                h1.symm
            _ = (c 0 * 1 + c 1 * 0 + c 2 * (det2 (w (L tj)) (w i₁) / Δ) +
                  c 3 * (det2 (w (L tk)) (w i₁) / Δ)) * (w i₀).2 +
                (c 0 * 0 + c 1 * 1 + c 2 * (det2 (w i₀) (w (L tj)) / Δ) +
                  c 3 * (det2 (w i₀) (w (L tk)) / Δ)) * (w i₁).2 := by
                rw [hcomb1, hcomb2]
            _ = c 0 * (w i₀).2 + c 1 * (w i₁).2 +
                c 2 * ((det2 (w (L tj)) (w i₁) / Δ) * (w i₀).2 +
                  (det2 (w i₀) (w (L tj)) / Δ) * (w i₁).2) +
                c 3 * ((det2 (w (L tk)) (w i₁) / Δ) * (w i₀).2 +
                  (det2 (w i₀) (w (L tk)) / Δ) * (w i₁).2) := by ring
            _ = c 0 * (w i₀).2 + c 1 * (w i₁).2 + c 2 * (w (L tj)).2 + c 3 * (w (L tk)).2 := by
                rw [h2, h3]
        let j_drop : Fin (n + 1) := L ti
        let p_idx : Fin (n + 1) := L tj
        let q_idx : Fin (n + 1) := L tk
        have hdrop_ne0 : j_drop ≠ i₀ := hL_ne0 ti
        have hdrop_ne1 : j_drop ≠ i₁ := hL_ne1 ti
        have hp_ne0 : p_idx ≠ i₀ := hL_ne0 tj
        have hp_ne1 : p_idx ≠ i₁ := hL_ne1 tj
        have hq_ne0 : q_idx ≠ i₀ := hL_ne0 tk
        have hq_ne1 : q_idx ≠ i₁ := hL_ne1 tk
        have hdrop_nep : j_drop ≠ p_idx := hL_inj.ne ht_ne_ij
        have hdrop_neq : j_drop ≠ q_idx := hL_inj.ne ht_ne_ik
        have hp_neq : p_idx ≠ q_idx := hL_inj.ne ht_ne_jk
        let v_drop : Fin (n + 1) → ℝ := fun l =>
          if l = j_drop then 1
          else if l = i₀ then -c 0
          else if l = i₁ then -c 1
          else if l = p_idx then -c 2
          else if l = q_idx then -c 3
          else 0
        have hv_drop_ker1 : ∑ l : Fin (n + 1), v_drop l * (w l).1 = 0 := by
          have hsub : ({j_drop, i₀, i₁, p_idx, q_idx} : Finset (Fin (n + 1))) ⊆ Finset.univ :=
            Finset.subset_univ _
          rw [← Finset.sum_subset hsub]
          · simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, not_or,
              Finset.sum_singleton, hdrop_ne0, hdrop_ne1, hdrop_nep, hdrop_neq,
              hi01, hp_ne0.symm, hq_ne0.symm, hp_ne1.symm, hq_ne1.symm, hp_neq,
              not_false_eq_true, and_self]
            simp only [v_drop, ite_true, hdrop_ne0.symm, hdrop_ne1.symm, hdrop_nep.symm,
              hdrop_neq.symm, hi01.symm, hp_ne0, hp_ne1, hq_ne0, hq_ne1, hp_neq.symm, ite_false]
            linarith [hw_rel1]
          · intro l _ hl
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
            simp [v_drop, hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2]
        have hv_drop_ker2 : ∑ l : Fin (n + 1), v_drop l * (w l).2 = 0 := by
          have hsub : ({j_drop, i₀, i₁, p_idx, q_idx} : Finset (Fin (n + 1))) ⊆ Finset.univ :=
            Finset.subset_univ _
          rw [← Finset.sum_subset hsub]
          · simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, not_or,
              Finset.sum_singleton, hdrop_ne0, hdrop_ne1, hdrop_nep, hdrop_neq,
              hi01, hp_ne0.symm, hq_ne0.symm, hp_ne1.symm, hq_ne1.symm, hp_neq,
              not_false_eq_true, and_self]
            simp only [v_drop, ite_true, hdrop_ne0.symm, hdrop_ne1.symm, hdrop_nep.symm,
              hdrop_neq.symm, hi01.symm, hp_ne0, hp_ne1, hq_ne0, hq_ne1, hp_neq.symm, ite_false]
            linarith [hw_rel2]
          · intro l _ hl
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
            simp [v_drop, hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2]
        have hv_drop_half : ∀ l : Fin (n + 1), l ≠ j_drop → |v_drop l| ≤ 1 / 2 := by
          intro l hl
          simp only [v_drop, hl, ite_false]
          split_ifs
          · rw [abs_neg]; exact hc_le 0
          · rw [abs_neg]; exact hc_le 1
          · rw [abs_neg]; exact hc_le 2
          · rw [abs_neg]; exact hc_le 3
          · norm_num
        have hcard_sub : Fintype.card (Fin n) = Fintype.card {l : Fin (n + 1) // l ≠ j_drop} := by
          rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
          omega
        let e : Fin n ≃ {l : Fin (n + 1) // l ≠ j_drop} := Fintype.equivOfCardEq hcard_sub
        let emb : Fin n ↪ Fin (n + 1) :=
          ⟨fun x => (e x).1, fun x y hxy => e.injective (Subtype.ext hxy)⟩
        have hemb_apply : ∀ x : Fin n, emb x = (e x).1 := fun _ => rfl
        let w_sub : Fin n → ℝ × ℝ := fun x => w (emb x)
        have hspan_sub : ∃ a b : Fin n, det2 (w_sub a) (w_sub b) ≠ 0 := by
          refine ⟨e.symm ⟨i₀, hdrop_ne0.symm⟩, e.symm ⟨i₁, hdrop_ne1.symm⟩, ?_⟩
          simp only [w_sub, hemb_apply, Equiv.apply_symm_apply]
          exact hdet_ne
        obtain ⟨A', k', v', hdisj', hker', hvk', hv1', hvhalf'⟩ := ih (by omega) w_sub hspan_sub
        have hdim_eq : n + 1 - 2 = (n - 2) + 1 := by omega
        let idx_cast : Fin (n + 1 - 2) ≃ Fin ((n - 2) + 1) := finCongr hdim_eq
        let A : Fin (n + 1 - 2) → Finset (Fin (n + 1)) := fun m =>
          Fin.lastCases ({j_drop} : Finset (Fin (n + 1))) (fun m' => (A' m').map emb) (idx_cast m)
        let k : Fin (n + 1 - 2) → Fin (n + 1) := fun m =>
          Fin.lastCases j_drop (fun m' => emb (k' m')) (idx_cast m)
        let lift : (Fin n → ℝ) → (Fin (n + 1) → ℝ) := fun f l =>
          if h : l = j_drop then 0 else f (e.symm ⟨l, h⟩)
        let v : Fin (n + 1 - 2) → (Fin (n + 1) → ℝ) := fun m =>
          Fin.lastCases v_drop (fun m' => lift (v' m')) (idx_cast m)
        have hlift_sum : ∀ (f : Fin n → ℝ) (g : Fin (n + 1) → ℝ),
            ∑ l : Fin (n + 1), lift f l * g l = ∑ x : Fin n, f x * g (emb x) := by
          intro f g
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j_drop)]
          have h0 : lift f j_drop * g j_drop = 0 := by simp [lift]
          rw [h0, zero_add]
          symm
          refine Finset.sum_nbij (fun x => emb x) ?_ ?_ ?_ ?_
          · intro x _
            exact Finset.mem_erase.mpr ⟨(e x).2, Finset.mem_univ _⟩
          · intro x _ y _ hxy
            exact emb.injective hxy
          · intro l hl
            have hne : l ≠ j_drop := (Finset.mem_erase.mp hl).1
            exact ⟨e.symm ⟨l, hne⟩, Finset.mem_univ _, by simp [hemb_apply]⟩
          · intro x _
            have hne : emb x ≠ j_drop := (e x).2
            have heq : (⟨emb x, hne⟩ : {l : Fin (n + 1) // l ≠ j_drop}) = e x := Subtype.ext rfl
            simp only [lift, hne, dite_false, heq, Equiv.symm_apply_apply]
        refine ⟨A, k, v, ?_, ?_, ?_, ?_, ?_⟩
        · intro m1 m2 hm
          have hne : idx_cast m1 ≠ idx_cast m2 := idx_cast.injective.ne hm
          simp only [A]
          rcases fin_eq_last_or_castSucc (idx_cast m1) with h1 | ⟨m1', h1⟩ <;>
            rcases fin_eq_last_or_castSucc (idx_cast m2) with h2 | ⟨m2', h2⟩
          · exact absurd (h1.trans h2.symm) hne
          · rw [h1, h2]
            simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Finset.disjoint_singleton_left,
              Finset.mem_map]
            rintro ⟨x, _, hx⟩
            exact (e x).2 hx
          · rw [h1, h2]
            simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Finset.disjoint_singleton_right,
              Finset.mem_map]
            rintro ⟨x, _, hx⟩
            exact (e x).2 hx
          · rw [h1, h2]
            simp only [Fin.lastCases_castSucc]
            have hne' : m1' ≠ m2' := fun h => hne (by rw [h1, h2, h])
            exact disjoint_map_emb emb (hdisj' hne')
        · intro m
          simp only [v]
          rcases fin_eq_last_or_castSucc (idx_cast m) with h | ⟨m', h⟩
          · rw [h]
            simp only [Fin.lastCases_last]
            exact ⟨hv_drop_ker1, hv_drop_ker2⟩
          · rw [h]
            simp only [Fin.lastCases_castSucc]
            rw [hlift_sum, hlift_sum]
            exact hker' m'
        · intro m
          simp only [v, k]
          rcases fin_eq_last_or_castSucc (idx_cast m) with h | ⟨m', h⟩
          · rw [h]
            simp only [Fin.lastCases_last]
            simp [v_drop]
          · rw [h]
            simp only [Fin.lastCases_castSucc]
            have hne : emb (k' m') ≠ j_drop := (e (k' m')).2
            have heq : (⟨emb (k' m'), hne⟩ : {l : Fin (n + 1) // l ≠ j_drop}) = e (k' m') :=
              Subtype.ext rfl
            simp only [lift, hne, dite_false, heq, Equiv.symm_apply_apply]
            exact hvk' m'
        · intro m l
          simp only [v]
          rcases fin_eq_last_or_castSucc (idx_cast m) with h | ⟨m', h⟩
          · rw [h]
            simp only [Fin.lastCases_last]
            by_cases hl : l = j_drop
            · subst hl; simp [v_drop]
            · linarith [hv_drop_half l hl]
          · rw [h]
            simp only [Fin.lastCases_castSucc, lift]
            split_ifs
            · norm_num
            · exact hv1' m' _
        · intro m l hl
          simp only [A, v] at hl ⊢
          rcases fin_eq_last_or_castSucc (idx_cast m) with h | ⟨m', h⟩
          · rw [h] at hl ⊢
            simp only [Fin.lastCases_last, Finset.mem_singleton] at hl ⊢
            exact hv_drop_half l hl
          · rw [h] at hl ⊢
            simp only [Fin.lastCases_castSucc] at hl ⊢
            simp only [lift]
            split_ifs with hlj
            · norm_num
            · apply hvhalf' m'
              intro hmem
              apply hl
              rw [Finset.mem_map]
              exact ⟨e.symm ⟨l, hlj⟩, hmem, by simp [hemb_apply]⟩

end OMA.Proof_arxiv_2610_06141_R1_H1

theorem OMA.solution : OMA.R_arxiv_2610_06141_R1.H1 := by
  intro N V hV hcod lam hlam
  have hdim_pos : 0 < Module.finrank ℝ V :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hV)
  have hN3 : 3 ≤ N := by omega
  have hq : Module.finrank ℝ ((Fin N → ℝ) ⧸ V) = 2 := by
    have hsum := Submodule.finrank_quotient_add_finrank V
    have htot : Module.finrank ℝ (Fin N → ℝ) = N := by simp
    omega
  let eq2 : ((Fin N → ℝ) ⧸ V) ≃ₗ[ℝ] (ℝ × ℝ) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hq]; simp)
  let φ : (Fin N → ℝ) →ₗ[ℝ] (ℝ × ℝ) := eq2.toLinearMap.comp V.mkQ
  have hmem_iff : ∀ x : Fin N → ℝ, x ∈ V ↔ φ x = 0 := by
    intro x
    simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe, map_eq_zero_iff _ eq2.injective,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  let w : Fin N → ℝ × ℝ := fun l => φ (Pi.single l (1 : ℝ))
  have hφ_eq : ∀ x : Fin N → ℝ,
      φ x = (∑ l : Fin N, x l * (w l).1, ∑ l : Fin N, x l * (w l).2) := by
    intro x
    have hx : x = ∑ l : Fin N, x l • Pi.single l (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    ext
    · simp only [map_smul, Prod.fst_sum, Prod.smul_fst, smul_eq_mul, w]
    · simp only [map_smul, Prod.snd_sum, Prod.smul_snd, smul_eq_mul, w]
  have hφ_surj : Function.Surjective φ := eq2.surjective.comp (Submodule.mkQ_surjective V)
  obtain ⟨x₁, hx₁⟩ := hφ_surj (1, 0)
  obtain ⟨x₂, hx₂⟩ := hφ_surj (0, 1)
  have hspan : ∃ i j : Fin N, OMA.Proof_arxiv_2610_06141_R1_H1.det2 (w i) (w j) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsum0 : ∑ i : Fin N, ∑ j : Fin N,
        x₁ i * x₂ j * OMA.Proof_arxiv_2610_06141_R1_H1.det2 (w i) (w j) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rw [hall i j, mul_zero]
    have hsum1 : ∑ i : Fin N, ∑ j : Fin N,
        x₁ i * x₂ j * OMA.Proof_arxiv_2610_06141_R1_H1.det2 (w i) (w j) = 1 := by
      have h1 : (1 : ℝ) = ∑ l : Fin N, x₁ l * (w l).1 :=
        congrArg Prod.fst (hx₁.symm.trans (hφ_eq x₁))
      have h2 : (0 : ℝ) = ∑ l : Fin N, x₁ l * (w l).2 :=
        congrArg Prod.snd (hx₁.symm.trans (hφ_eq x₁))
      have h3 : (0 : ℝ) = ∑ l : Fin N, x₂ l * (w l).1 :=
        congrArg Prod.fst (hx₂.symm.trans (hφ_eq x₂))
      have h4 : (1 : ℝ) = ∑ l : Fin N, x₂ l * (w l).2 :=
        congrArg Prod.snd (hx₂.symm.trans (hφ_eq x₂))
      have hexp : (∑ i : Fin N, x₁ i * (w i).1) * (∑ j : Fin N, x₂ j * (w j).2) -
          (∑ i : Fin N, x₁ i * (w i).2) * (∑ j : Fin N, x₂ j * (w j).1) =
          ∑ i : Fin N, ∑ j : Fin N,
            x₁ i * x₂ j * OMA.Proof_arxiv_2610_06141_R1_H1.det2 (w i) (w j) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, OMA.Proof_arxiv_2610_06141_R1_H1.det2]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [← hexp, ← h1, ← h2, ← h3, ← h4]
      norm_num
    linarith
  obtain ⟨A, k, v, hdisj, hker, hvk, hv1, hvhalf⟩ :=
    OMA.Proof_arxiv_2610_06141_R1_H1.domination_ge3 N hN3 w hspan
  have hdim_eq : Module.finrank ℝ V = N - 2 := by omega
  let e : Fin (Module.finrank ℝ V) ≃ Fin (N - 2) := finCongr hdim_eq
  refine OMA.R_arxiv_2610_06141_R1.distance_le_of_domination V hV
    (fun i => A (e i))
    (fun i j hij => hdisj (e.injective.ne hij))
    (fun i => k (e i))
    (fun i => ⟨v (e i), (hmem_iff _).mpr (by
      rw [hφ_eq]
      ext
      · exact (hker (e i)).1
      · exact (hker (e i)).2)⟩)
    (fun i => hvk (e i))
    (fun i l => hv1 (e i) l)
    (fun i l hl => hvhalf (e i) l hl)
    hlam
