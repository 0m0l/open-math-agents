import OMAStatements.S_mo_355954
import Mathlib

-- Problem: Densest safe disk packing
-- Upstream: formal-conjectures statements/mo-355954.lean:0 (declaration OMA.S_mo_355954.main)
-- Credit: @isaiahadams7 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory

namespace OMA.S_mo_355954

abbrev E2 := EuclideanSpace ℝ (Fin 2)

lemma coord_dist_le (p q : E2) (i : Fin 2) : |p i - q i| ≤ dist p q := by
  rw [dist_eq_norm]
  have := PiLp.norm_apply_le (p - q) i
  simpa [Real.norm_eq_abs] using this

lemma area_bound (c : Finset E2) (r lo hi : ℝ) (hr : 0 < r)
    (hsep : ∀ p ∈ c, ∀ q ∈ c, p ≠ q → 2 * r ≤ dist p q)
    (hbox : ∀ p ∈ c, ∀ i : Fin 2, lo + r ≤ p i ∧ p i ≤ hi - r) (hlh : lo ≤ hi) :
    (c.card : ℝ) * (r ^ 2 * Real.pi) ≤ (hi - lo) ^ 2 := by
  have hU : volume (⋃ p ∈ c, Metric.ball p r) = c.card * (ENNReal.ofReal r ^ 2 * ENNReal.ofReal Real.pi) := by
    rw [measure_biUnion_finset]
    · simp [EuclideanSpace.volume_ball_fin_two]
    · intro p hp q hq hpq
      exact Metric.ball_disjoint_ball (by linarith [hsep p hp q hq hpq])
    · intro b _; exact measurableSet_ball
  have hsub : (⋃ p ∈ c, Metric.ball p r) ⊆ (WithLp.ofLp ⁻¹' Set.Icc (fun _ : Fin 2 => lo) (fun _ => hi)) := by
    intro q hq
    simp only [Set.mem_iUnion, Metric.mem_ball] at hq
    obtain ⟨p, hp, hd⟩ := hq
    simp only [Set.mem_preimage, Set.mem_Icc]
    constructor
    · intro i
      have h1 := coord_dist_le q p i
      have h2 := (hbox p hp i).1
      have : |q i - p i| < r := lt_of_le_of_lt h1 hd
      change lo ≤ q i
      linarith [neg_abs_le (q i - p i)]
    · intro i
      have h1 := coord_dist_le q p i
      have h2 := (hbox p hp i).2
      have : |q i - p i| < r := lt_of_le_of_lt h1 hd
      change q i ≤ hi
      linarith [le_abs_self (q i - p i)]
  have hB : volume (WithLp.ofLp ⁻¹' Set.Icc (fun _ : Fin 2 => lo) (fun _ => hi) : Set E2)
      = ENNReal.ofReal (hi - lo) ^ 2 := by
    rw [(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage measurableSet_Icc.nullMeasurableSet,
      Real.volume_Icc_pi]
    simp [sq]
  have hle := measure_mono (μ := volume) hsub
  rw [hU, hB] at hle
  have h1 : ((c.card : ENNReal) * (ENNReal.ofReal r ^ 2 * ENNReal.ofReal Real.pi))
      = ENNReal.ofReal ((c.card : ℝ) * (r ^ 2 * Real.pi)) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow hr.le, ENNReal.ofReal_natCast]
  rw [h1, ← ENNReal.ofReal_pow (by linarith)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle

lemma safe_card_bound {a R : ℝ} {k : ℕ} {s : Finset E2} (h : SafePacking a R k s) :
    (s.card : ℝ) * Real.pi ≤ a ^ 2 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · simp; positivity
  have h1 := (h.1 p hp 0)
  have := area_bound s 1 0 a one_pos (by
      intro p hp q hq hpq; have := h.2.1 p hp q hq hpq; linarith)
    (by intro p hp i; have := h.1 p hp i; constructor <;> linarith) (by linarith)
  simpa using this

lemma pp_card_bound {L : ℝ} {c : Finset E2} (h : PointPacking L c) :
    (c.card : ℝ) * (Real.pi / 4) ≤ (L + 1) ^ 2 := by
  rcases c.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · simp; positivity
  have h1 := (h.1 p hp 0)
  have := area_bound c (1/2) (-1/2) (L + 1/2) (by norm_num) (by
      intro p hp q hq hpq; have := h.2 p hp q hq hpq; linarith)
    (by intro p hp i; have := h.1 p hp i; constructor <;> linarith) (by linarith)
  have e : L + 1/2 - (-1/2) = L + 1 := by ring
  rw [e] at this
  nlinarith [this]

lemma isGreatest_sSup_of_bdd (S : Set ℕ) (h0 : 0 ∈ S) (B : ℕ) (hB : ∀ m ∈ S, m ≤ B) :
    IsGreatest S (sSup S) := by
  have hbdd : BddAbove S := ⟨B, hB⟩
  exact ⟨Nat.sSup_mem ⟨0, h0⟩ hbdd, fun m hm => le_csSup hbdd hm⟩

lemma safe_isGreatest (a R : ℝ) (k : ℕ) :
    IsGreatest {m : ℕ | ∃ s, SafePacking a R k s ∧ s.card = m} (maxSafePacking a R k) := by
  refine isGreatest_sSup_of_bdd _ ?_ (Nat.floor (a ^ 2 / Real.pi)) ?_
  · exact ⟨∅, ⟨by simp, by simp, by simp⟩, rfl⟩
  rintro m ⟨s, hs, rfl⟩
  apply Nat.le_floor
  rw [le_div_iff₀ Real.pi_pos]
  exact safe_card_bound hs

lemma pp_isGreatest (L : ℝ) :
    IsGreatest {m : ℕ | ∃ c, PointPacking L c ∧ c.card = m} (maxPointPacking L) := by
  refine isGreatest_sSup_of_bdd _ ?_ (Nat.floor ((L + 1) ^ 2 / (Real.pi / 4))) ?_
  · exact ⟨∅, ⟨by simp, by simp⟩, rfl⟩
  rintro m ⟨s, hs, rfl⟩
  apply Nat.le_floor
  rw [le_div_iff₀ (by positivity)]
  exact pp_card_bound hs

lemma le_maxSafe {a R : ℝ} {k : ℕ} {s : Finset E2} (h : SafePacking a R k s) :
    s.card ≤ maxSafePacking a R k := (safe_isGreatest a R k).2 ⟨s, h, rfl⟩

lemma le_maxPP {L : ℝ} {c : Finset E2} (h : PointPacking L c) :
    c.card ≤ maxPointPacking L := (pp_isGreatest L).2 ⟨c, h, rfl⟩

lemma maxPP_mono {L L' : ℝ} (h : L ≤ L') : maxPointPacking L ≤ maxPointPacking L' := by
  obtain ⟨c, hc, he⟩ := (pp_isGreatest L).1
  rw [← he]
  apply le_maxPP
  exact ⟨fun p hp i => ⟨(hc.1 p hp i).1, le_trans (hc.1 p hp i).2 h⟩, hc.2⟩

lemma filter_card_le {a R : ℝ} {k : ℕ} {s : Finset E2} (h : SafePacking a R k s) (p : E2) (hp : p ∈ s)
    (T : Finset E2) (hT : ∀ q ∈ T, q ∈ s ∧ q ≠ p ∧ dist p q < R) : T.card ≤ k - 1 := by
  refine le_trans (Finset.card_le_card ?_) (h.2.2 p hp)
  intro q hq
  simp only [Finset.mem_filter]
  exact ⟨(hT q hq).1, (hT q hq).2⟩

lemma safe_of {a R : ℝ} {k : ℕ} {s : Finset E2}
    (h1 : ∀ p ∈ s, ∀ i : Fin 2, 1 ≤ p i ∧ p i ≤ a - 1)
    (h2 : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → 2 ≤ dist p q)
    (h3 : ∀ p ∈ s, ∃ T : Finset E2, T.card ≤ k - 1 ∧ ∀ q ∈ s, q ≠ p → dist p q < R → q ∈ T) :
    SafePacking a R k s := by
  refine ⟨h1, h2, ?_⟩
  intro p hp
  obtain ⟨T, hT, hT2⟩ := h3 p hp
  refine le_trans (Finset.card_le_card ?_) hT
  intro q hq
  have hq' : q ∈ s ∧ q ≠ p ∧ dist p q < R := by simpa only [Finset.mem_filter] using hq
  exact hT2 q hq'.1 hq'.2.1 hq'.2.2

end OMA.S_mo_355954

namespace OMA.S_mo_355954

lemma cover {a R : ℝ} {k : ℕ} {s : Finset E2} (h : SafePacking a R k s) (hk : 0 < k) :
    ∃ I ⊆ s, s.card ≤ k * I.card ∧ ∀ p ∈ I, ∀ q ∈ I, p ≠ q → R ≤ dist p q := by
  classical
  let F := s.powerset.filter (fun I => ∀ p ∈ I, ∀ q ∈ I, p ≠ q → R ≤ dist p q)
  have hne : F.Nonempty := ⟨∅, by simp [F]⟩
  obtain ⟨I, hIF, hImax⟩ := F.exists_max_image Finset.card hne
  simp only [F, Finset.mem_filter, Finset.mem_powerset] at hIF hImax
  refine ⟨I, hIF.1, ?_, hIF.2⟩
  have hcov : ∀ p ∈ s, ∃ q ∈ I, p = q ∨ dist q p < R := by
    intro p hp
    by_contra hcon
    push_neg at hcon
    have hpI : p ∉ I := fun hpI => (hcon p hpI).1 rfl
    have := hImax (insert p I) ⟨Finset.insert_subset hp hIF.1, ?_⟩
    · rw [Finset.card_insert_of_notMem hpI] at this; omega
    · intro x hx y hy hxy
      rw [Finset.mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact absurd rfl hxy
      · rw [dist_comm]; exact (hcon y hy).2
      · exact (hcon x hx).2
      · exact hIF.2 x hx y hy hxy
  let N : E2 → Finset E2 := fun q => s.filter (fun p => p = q ∨ dist q p < R)
  have hsub : s ⊆ I.biUnion N := by
    intro p hp
    obtain ⟨q, hq, h'⟩ := hcov p hp
    exact Finset.mem_biUnion.2 ⟨q, hq, Finset.mem_filter.2 ⟨hp, h'⟩⟩
  have hN : ∀ q ∈ I, (N q).card ≤ k := by
    intro q hq
    have hqs := hIF.1 hq
    have h1 : ((N q).erase q).card ≤ k - 1 := filter_card_le h q hqs _ (by
      intro x hx
      rw [Finset.mem_erase] at hx
      have := Finset.mem_filter.1 hx.2
      exact ⟨this.1, hx.1, this.2.resolve_left hx.1⟩)
    have h2 := Finset.pred_card_le_card_erase (s := N q) (a := q)
    omega
  calc s.card ≤ (I.biUnion N).card := Finset.card_le_card hsub
    _ ≤ ∑ q ∈ I, (N q).card := Finset.card_biUnion_le
    _ ≤ ∑ q ∈ I, k := Finset.sum_le_sum hN
    _ = k * I.card := by simp [mul_comm]

lemma exists_max_safe (a R : ℝ) (k : ℕ) :
    ∃ s, SafePacking a R k s ∧ s.card = maxSafePacking a R k := (safe_isGreatest a R k).1

lemma part_k1 {a R : ℝ} {k : ℕ} (hk : 0 < k) :
    maxSafePacking a R k ≤ k * maxSafePacking a R 1 := by
  obtain ⟨s, hs, he⟩ := exists_max_safe a R k
  obtain ⟨I, hIs, hcard, hsep⟩ := cover hs hk
  have hI : SafePacking a R 1 I := by
    refine safe_of (fun p hp => hs.1 p (hIs hp)) (fun p hp q hq => hs.2.1 p (hIs hp) q (hIs hq)) ?_
    intro p hp
    refine ⟨∅, by simp, ?_⟩
    intro q hq hqp hd
    exact absurd (hsep p hp q hq (Ne.symm hqp)) (not_le.2 hd)
  rw [← he]
  exact le_trans hcard (Nat.mul_le_mul_left _ (le_maxSafe hI))

lemma one_coord (i : Fin 2) : (!₂[(1:ℝ), 1] : E2) i = 1 := by
  fin_cases i <;> simp

lemma part_pp {R n : ℝ} {k : ℕ} (hR : 0 < R) (hk : 0 < k) :
    maxSafePacking (n * R) R k ≤ k * maxPointPacking (n - 2 / R) := by
  obtain ⟨s, hs, he⟩ := exists_max_safe (n * R) R k
  obtain ⟨I, hIs, hcard, hsep⟩ := cover hs hk
  let f : E2 → E2 := fun p => R⁻¹ • (p - !₂[(1:ℝ), 1])
  have hf : Function.Injective f := by
    intro p q hpq
    have := smul_right_injective E2 (inv_ne_zero hR.ne') hpq
    simpa using this
  have hfi : ∀ p : E2, ∀ i : Fin 2, f p i = R⁻¹ * (p i - 1) := by
    intro p i
    simp [f]
    left
    fin_cases i <;> simp
  have hfd : ∀ p q : E2, dist (f p) (f q) = R⁻¹ * dist p q := by
    intro p q
    simp only [f]
    rw [dist_smul₀, dist_sub_right, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR)]
  have hPP : PointPacking (n - 2 / R) (I.image f) := by
    constructor
    · intro p hp i
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      have hb := hs.1 q (hIs hq) i
      rw [hfi]
      have hRi : 0 < R⁻¹ := inv_pos.2 hR
      constructor
      · exact mul_nonneg hRi.le (by linarith)
      · have : R⁻¹ * (q i - 1) ≤ R⁻¹ * (n * R - 2) := mul_le_mul_of_nonneg_left (by linarith) hRi.le
        have e : R⁻¹ * (n * R - 2) = n - 2 / R := by field_simp
        linarith
    · intro p hp q hq hpq
      obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hq
      have hne : p' ≠ q' := fun h => hpq (h ▸ rfl)
      rw [hfd]
      have := hsep p' hp' q' hq' hne
      have e : R⁻¹ * R = 1 := inv_mul_cancel₀ hR.ne'
      nlinarith [inv_pos.2 hR]
  have := le_maxPP hPP
  rw [Finset.card_image_of_injective _ hf] at this
  rw [← he]
  exact le_trans hcard (Nat.mul_le_mul_left _ this)

lemma part_small {a R : ℝ} {k : ℕ} (hR : R ≤ 2) (hk : 0 < k) :
    maxSafePacking a R k = maxSafePacking a 2 1 := by
  apply le_antisymm
  · obtain ⟨s, hs, he⟩ := exists_max_safe a R k
    rw [← he]
    apply le_maxSafe
    refine safe_of hs.1 hs.2.1 ?_
    intro p hp
    refine ⟨∅, by simp, ?_⟩
    intro q hq hqp hd
    have := hs.2.1 p hp q hq (Ne.symm hqp)
    linarith
  · obtain ⟨s, hs, he⟩ := exists_max_safe a 2 1
    rw [← he]
    apply le_maxSafe
    refine safe_of hs.1 hs.2.1 ?_
    intro p hp
    refine ⟨∅, by simp, ?_⟩
    intro q hq hqp hd
    have := hs.2.1 p hp q hq (Ne.symm hqp)
    linarith

lemma part_tiny {a R : ℝ} {k : ℕ} (ha : a < 2) : maxSafePacking a R k = 0 := by
  obtain ⟨s, hs, he⟩ := exists_max_safe a R k
  rw [← he, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  have := hs.1 p hp 0
  linarith [this.1, this.2]

lemma dist_le_diag {a : ℝ} (p q : E2) (hp : ∀ i : Fin 2, 1 ≤ p i ∧ p i ≤ a - 1)
    (hq : ∀ i : Fin 2, 1 ≤ q i ∧ q i ≤ a - 1) : dist p q ≤ Real.sqrt 2 * (a - 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hq 0
  have h3 := hq 1
  have ha : 0 ≤ a - 2 := by linarith
  have e : Real.sqrt 2 * (a - 2) = Real.sqrt (2 * (a - 2) ^ 2) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq ha]
  rw [e]
  apply Real.sqrt_le_sqrt
  have : (p 0 - q 0) ^ 2 ≤ (a - 2) ^ 2 := by
    apply sq_le_sq' <;> linarith
  have : (p 1 - q 1) ^ 2 ≤ (a - 2) ^ 2 := by
    apply sq_le_sq' <;> linarith
  change (p.ofLp 0 - q.ofLp 0) ^ 2 + (p.ofLp 1 - q.ofLp 1) ^ 2 ≤ 2 * (a - 2) ^ 2
  linarith

lemma mk_coord0 (x y : ℝ) : (!₂[x, y] : E2) 0 = x := by simp
lemma mk_coord1 (x y : ℝ) : (!₂[x, y] : E2) 1 = y := by simp

lemma part_k {a R : ℝ} {k : ℕ} (hk : 0 < k) (h1 : 2 * (k : ℝ) ≤ a)
    (h2 : Real.sqrt 2 * (a - 2) < R) : maxSafePacking a R k = k := by
  apply le_antisymm
  · obtain ⟨s, hs, he⟩ := exists_max_safe a R k
    rw [← he]
    rcases s.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · simp
    have := filter_card_le hs p hp (s.erase p) (by
      intro q hq
      rw [Finset.mem_erase] at hq
      exact ⟨hq.2, hq.1, lt_of_le_of_lt (dist_le_diag p q (hs.1 p hp) (hs.1 q hq.2)) h2⟩)
    have h' := Finset.pred_card_le_card_erase (s := s) (a := p)
    omega
  · let g : ℕ → E2 := fun j => !₂[2 * (j : ℝ) + 1, 1]
    have hg : ∀ i j : ℕ, i ≠ j → 2 ≤ dist (g i) (g j) := by
      intro i j hij
      have := coord_dist_le (g i) (g j) 0
      have e1 : (g i) 0 = 2 * (i : ℝ) + 1 := mk_coord0 _ _
      have e2 : (g j) 0 = 2 * (j : ℝ) + 1 := mk_coord0 _ _
      rw [e1, e2] at this
      have hij' : (i : ℝ) ≠ j := by exact_mod_cast hij
      rcases lt_or_gt_of_ne hij' with h | h
      · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast (Nat.cast_lt.1 h)
        rw [abs_sub_comm] at *
        have := le_abs_self (2 * (j : ℝ) + 1 - (2 * i + 1))
        linarith
      · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast (Nat.cast_lt.1 h)
        have := le_abs_self (2 * (i : ℝ) + 1 - (2 * j + 1))
        linarith
    have ginj : Function.Injective g := by
      intro i j hij
      by_contra hne
      have := hg i j hne
      rw [hij, dist_self] at this
      norm_num at this
    let s := (Finset.range k).image g
    have hs : SafePacking a R k s := by
      refine safe_of ?_ ?_ ?_
      · intro p hp i
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hp
        have hj' : (j : ℝ) + 1 ≤ k := by exact_mod_cast (Finset.mem_range.1 hj)
        fin_cases i
        · simp only [g]
          change 1 ≤ (!₂[2 * (j : ℝ) + 1, 1] : E2) 0 ∧ (!₂[2 * (j : ℝ) + 1, 1] : E2) 0 ≤ a - 1
          rw [mk_coord0]
          constructor <;> nlinarith
        · simp only [g]
          change 1 ≤ (!₂[2 * (j : ℝ) + 1, 1] : E2) 1 ∧ (!₂[2 * (j : ℝ) + 1, 1] : E2) 1 ≤ a - 1
          rw [mk_coord1]
          have : (1 : ℝ) ≤ k := by exact_mod_cast hk
          constructor <;> linarith
      · intro p hp q hq hpq
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hq
        exact hg i j (fun h => hpq (h ▸ rfl))
      · intro p hp
        refine ⟨s.erase p, ?_, ?_⟩
        · rw [Finset.card_erase_of_mem hp, Finset.card_image_of_injective _ ginj, Finset.card_range]
        · intro q hq hqp _
          exact Finset.mem_erase.2 ⟨hqp, hq⟩
    have := le_maxSafe hs
    rwa [Finset.card_image_of_injective _ ginj, Finset.card_range] at this

end OMA.S_mo_355954

namespace OMA.S_mo_355954

lemma grid_lower {L : ℝ} (hL : 0 ≤ L) : (Nat.floor L + 1) ^ 2 ≤ maxPointPacking L := by
  set m := Nat.floor L
  let g : ℕ × ℕ → E2 := fun ij => !₂[(ij.1 : ℝ), (ij.2 : ℝ)]
  have hg0 : ∀ ij, (g ij) 0 = ij.1 := fun ij => mk_coord0 _ _
  have hg1 : ∀ ij, (g ij) 1 = ij.2 := fun ij => mk_coord1 _ _
  have ginj : Function.Injective g := by
    intro x y hxy
    have h0 := hg0 x
    have h1 := hg1 x
    rw [hxy, hg0] at h0
    rw [hxy, hg1] at h1
    exact Prod.ext (Nat.cast_injective (R := ℝ) h0.symm) (Nat.cast_injective (R := ℝ) h1.symm)
  let c := (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).image g
  have hmL : (m : ℝ) ≤ L := Nat.floor_le hL
  have hc : PointPacking L c := by
    constructor
    · intro p hp i
      obtain ⟨ij, hij, rfl⟩ := Finset.mem_image.1 hp
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hij
      have a1 : (ij.1 : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 hij.1
      have a2 : (ij.2 : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 hij.2
      fin_cases i
      · change 0 ≤ (g ij) 0 ∧ (g ij) 0 ≤ L
        rw [hg0]; exact ⟨by positivity, by linarith⟩
      · change 0 ≤ (g ij) 1 ∧ (g ij) 1 ≤ L
        rw [hg1]; exact ⟨by positivity, by linarith⟩
    · intro p hp q hq hpq
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hq
      have hxy : x ≠ y := fun h => hpq (h ▸ rfl)
      by_cases h1 : x.1 = y.1
      · have h2 : x.2 ≠ y.2 := fun h2 => hxy (Prod.ext h1 h2)
        have := coord_dist_le (g x) (g y) 1
        rw [hg1, hg1] at this
        have : (1 : ℝ) ≤ |(x.2 : ℝ) - y.2| := by
          rcases Nat.lt_or_gt_of_ne h2 with h | h
          · have : (x.2 : ℝ) + 1 ≤ y.2 := by exact_mod_cast h
            rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
          · have : (y.2 : ℝ) + 1 ≤ x.2 := by exact_mod_cast h
            exact le_trans (by linarith) (le_abs_self _)
        linarith
      · have := coord_dist_le (g x) (g y) 0
        rw [hg0, hg0] at this
        have : (1 : ℝ) ≤ |(x.1 : ℝ) - y.1| := by
          rcases Nat.lt_or_gt_of_ne h1 with h | h
          · have : (x.1 : ℝ) + 1 ≤ y.1 := by exact_mod_cast h
            rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
          · have : (y.1 : ℝ) + 1 ≤ x.1 := by exact_mod_cast h
            exact le_trans (by linarith) (le_abs_self _)
        linarith
  have := le_maxPP hc
  rwa [Finset.card_image_of_injective _ ginj, Finset.card_product, Finset.card_range, ← sq] at this

lemma norm_sub_lower (a b c d : E2) : dist a c - dist b d ≤ dist (a + b) (c + d) := by
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
  have : a - c = (a + b - (c + d)) - (b - d) := by abel
  rw [this]
  linarith [norm_sub_le (a + b - (c + d)) (b - d)]

lemma part_asymp (n ε : ℝ) (k : ℕ) (hn : 0 < n) (hε : 0 < ε) (hεn : ε < n) (hk : 0 < k) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      k * maxPointPacking (n - ε) ≤ maxSafePacking (n * R) R k := by
  obtain ⟨c, hc, he⟩ := (pp_isGreatest (n - ε)).1
  have hnε : 0 < n - ε := by linarith
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨(8 * k + 4) * (n + 1) / ε + 2, by positivity, ?_⟩
  intro R hR
  have hR2 : 2 ≤ R := by
    have : 0 ≤ (8 * k + 4) * (n + 1) / ε := by positivity
    linarith
  have hRε : (8 * k + 4) * (n + 1) ≤ (R - 2) * ε := by
    have : (8 * k + 4) * (n + 1) / ε ≤ R - 2 := by linarith
    rwa [div_le_iff₀ hε] at this
  -- key real facts
  set t := (n - ε / 2) / (n - ε) with ht
  have htR : R * t * (n - ε) = R * (n - ε / 2) := by
    rw [ht]; field_simp
  have hgap : R + 2 * k ≤ R * t := by
    have e : R * t = R + R * (ε / 2) / (n - ε) := by
      rw [ht]; field_simp; ring
    rw [e]
    have : 2 * k * (n - ε) ≤ R * (ε / 2) := by nlinarith
    have : 2 * (k : ℝ) ≤ R * (ε / 2) / (n - ε) := by rw [le_div_iff₀ hnε]; linarith
    linarith
  have hmargin : 2 * k + 1 ≤ R * ε / 4 := by nlinarith
  have htpos : 0 < R * t := by nlinarith
  let w : ℕ → E2 := fun j => !₂[R * ε / 4 + 2 * j, R * ε / 4]
  let g : E2 × ℕ → E2 := fun xj => (R * t) • xj.1 + w xj.2
  have hg0 : ∀ xj : E2 × ℕ, (g xj) 0 = R * t * xj.1 0 + (R * ε / 4 + 2 * xj.2) := by
    intro xj
    simp [g, w]
  have hg1 : ∀ xj : E2 × ℕ, (g xj) 1 = R * t * xj.1 1 + R * ε / 4 := by
    intro xj
    simp [g, w]
  have hw : ∀ i j : ℕ, i < k → j < k → dist (w i) (w j) ≤ 2 * k := by
    intro i j hi hj
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
    simp only [w, mk_coord0, mk_coord1]
    have hi' : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
    have hj' : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
    have hi0 : (0 : ℝ) ≤ i := by positivity
    have hj0 : (0 : ℝ) ≤ j := by positivity
    simp
    rw [Real.sqrt_sq_eq_abs, abs_le]
    constructor <;> nlinarith
  have hcross : ∀ x ∈ c, ∀ y ∈ c, ∀ i j : ℕ, i < k → j < k → x ≠ y →
      R ≤ dist (g (x, i)) (g (y, j)) := by
    intro x hx y hy i j hi hj hxy
    have h1 := norm_sub_lower ((R * t) • x) (w i) ((R * t) • y) (w j)
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos htpos] at h1
    have h2 := hc.2 x hx y hy hxy
    have h3 := hw i j hi hj
    change R * t * dist x y - dist (w i) (w j) ≤ dist (g (x, i)) (g (y, j)) at h1
    nlinarith
  have hsame : ∀ x : E2, ∀ i j : ℕ, i ≠ j → 2 ≤ dist (g (x, i)) (g (x, j)) := by
    intro x i j hij
    have := coord_dist_le (g (x, i)) (g (x, j)) 0
    rw [hg0, hg0] at this
    simp only at this
    have : (2 : ℝ) ≤ |R * t * x 0 + (R * ε / 4 + 2 * i) - (R * t * x 0 + (R * ε / 4 + 2 * j))| := by
      rcases Nat.lt_or_gt_of_ne hij with h | h
      · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
        rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
      · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
        exact le_trans (by linarith) (le_abs_self _)
    linarith
  let D := c ×ˢ Finset.range k
  have hsep : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → 2 ≤ dist (g a) (g b) := by
    rintro ⟨x, i⟩ ha ⟨y, j⟩ hb hab
    rw [Finset.mem_product, Finset.mem_range] at ha hb
    by_cases hxy : x = y
    · subst hxy
      exact hsame x i j (fun h => hab (h ▸ rfl))
    · exact le_trans hR2 (hcross x ha.1 y hb.1 i j ha.2 hb.2 hxy)
  have ginj : Set.InjOn g D := by
    intro a ha b hb hab
    by_contra hne
    have := hsep a ha b hb hne
    rw [hab, dist_self] at this
    norm_num at this
  let s := D.image g
  have hs : SafePacking (n * R) R k s := by
    refine safe_of ?_ ?_ ?_
    · intro p hp i
      obtain ⟨⟨x, j⟩, hxj, rfl⟩ := Finset.mem_image.1 hp
      rw [Finset.mem_product, Finset.mem_range] at hxj
      have hj : (j : ℝ) + 1 ≤ k := by exact_mod_cast hxj.2
      have hj0 : (0 : ℝ) ≤ j := by positivity
      have hb := hc.1 x hxj.1
      have hRt : 0 ≤ R * t := htpos.le
      fin_cases i
      · change 1 ≤ (g (x, j)) 0 ∧ (g (x, j)) 0 ≤ n * R - 1
        rw [hg0]
        have b0 := hb 0
        have u1 : R * t * x 0 ≤ R * t * (n - ε) := mul_le_mul_of_nonneg_left b0.2 hRt
        have u2 : 0 ≤ R * t * x 0 := mul_nonneg hRt b0.1
        simp only
        constructor <;> nlinarith
      · change 1 ≤ (g (x, j)) 1 ∧ (g (x, j)) 1 ≤ n * R - 1
        rw [hg1]
        have b1 := hb 1
        have u1 : R * t * x 1 ≤ R * t * (n - ε) := mul_le_mul_of_nonneg_left b1.2 hRt
        have u2 : 0 ≤ R * t * x 1 := mul_nonneg hRt b1.1
        simp only
        constructor <;> nlinarith
    · intro p hp q hq hpq
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hq
      exact hsep a ha b hb (fun h => hpq (h ▸ rfl))
    · intro p hp
      obtain ⟨⟨x, i⟩, hxi, rfl⟩ := Finset.mem_image.1 hp
      rw [Finset.mem_product, Finset.mem_range] at hxi
      refine ⟨((Finset.range k).image (fun j => g (x, j))).erase (g (x, i)), ?_, ?_⟩
      · have h1 := Finset.card_erase_of_mem (s := (Finset.range k).image (fun j => g (x, j)))
          (Finset.mem_image.2 ⟨i, Finset.mem_range.2 hxi.2, rfl⟩)
        rw [h1]
        have := Finset.card_image_le (s := Finset.range k) (f := fun j => g (x, j))
        rw [Finset.card_range] at this
        omega
      · intro q hq hqp hd
        obtain ⟨⟨y, j⟩, hyj, rfl⟩ := Finset.mem_image.1 hq
        rw [Finset.mem_product, Finset.mem_range] at hyj
        by_cases hxy : x = y
        · subst hxy
          exact Finset.mem_erase.2 ⟨hqp, Finset.mem_image.2 ⟨j, Finset.mem_range.2 hyj.2, rfl⟩⟩
        · exact absurd (hcross x hxi.1 y hyj.1 i j hxi.2 hyj.2 hxy) (not_le.2 hd)
  have := le_maxSafe hs
  rw [Finset.card_image_of_injOn ginj, Finset.card_product, Finset.card_range, he] at this
  rw [mul_comm]; exact this

end OMA.S_mo_355954

open OMA.S_mo_355954 in
theorem OMA.solution : type_of% @OMA.S_mo_355954.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R n k hR hn hk
    dsimp only
    refine ⟨safe_isGreatest _ _ _, part_k1 hk, part_pp hR hk,
      le_trans (part_pp hR hk) (Nat.mul_le_mul_left _ (maxPP_mono (by
        have := div_pos two_pos hR; linarith))), ?_, part_tiny,
      fun h => part_small h hk, fun h => part_k hk h.1 h.2⟩
    obtain ⟨s, hs, he⟩ := exists_max_safe (n * R) R k
    rw [← he]
    exact safe_card_bound hs
  · intro L hL
    refine ⟨pp_isGreatest L, grid_lower hL, ?_⟩
    obtain ⟨c, hc, he⟩ := (pp_isGreatest L).1
    rw [← he]
    exact pp_card_bound hc
  · exact part_asymp
