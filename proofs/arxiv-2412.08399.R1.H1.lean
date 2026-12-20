import OMAReductions.R_arxiv_2412_08399_R1

-- Step arxiv-2412.08399.R1.H1: hypothesis H1 of reduction arxiv-2412.08399.R1
-- Credit: @markgoho

namespace OMA.Proof_arxiv_2412_08399_R1_H1

open Finset OMA.S_arxiv_2412_08399
open scoped Classical

private def usedCL (L : List Position) (c : ℕ) : Prop :=
  ∃ p ∈ L, c = p.1 ∨ c = p.2.1 ∨ c = p.2.2

private def usedDL (L : List Position) (d : ℕ) : Prop :=
  ∃ p ∈ L, d = p.2.1 - p.1 ∨ d = p.2.2 - p.2.1 ∨ d = p.2.2 - p.1

private def boundL : List Position → ℕ
  | [] => 0
  | p :: ps => max (max p.1 (max p.2.1 p.2.2)) (boundL ps)

private lemma usedCL_le_boundL {L : List Position} {c : ℕ} (h : usedCL L c) : c ≤ boundL L := by
  induction L with
  | nil => rcases h with ⟨_, hmem, _⟩; cases hmem
  | cons p ps ih =>
    rcases h with ⟨q, hq, hq'⟩
    simp only [List.mem_cons] at hq
    simp only [boundL]
    rcases hq with rfl | hq
    · rcases hq' with rfl | rfl | rfl <;> omega
    · have := ih ⟨q, hq, hq'⟩
      omega

private lemma usedDL_le_boundL {L : List Position} {d : ℕ} (h : usedDL L d) : d ≤ boundL L := by
  induction L with
  | nil => rcases h with ⟨_, hmem, _⟩; cases hmem
  | cons p ps ih =>
    rcases h with ⟨q, hq, hq'⟩
    simp only [List.mem_cons] at hq
    simp only [boundL]
    rcases hq with rfl | hq
    · rcases hq' with rfl | rfl | rfl <;> omega
    · have := ih ⟨q, hq, hq'⟩
      omega

private lemma exists_not_usedCL (L : List Position) : ∃ c, ¬ usedCL L c :=
  ⟨boundL L + 1, fun h => by have := usedCL_le_boundL h; omega⟩

private lemma exists_availL (L : List Position) (a : ℕ) :
    ∃ b, a < b ∧ ¬ usedCL L b ∧ ¬ usedDL L (b - a) :=
  ⟨a + boundL L + 1, by omega,
    fun h => by have := usedCL_le_boundL h; omega,
    fun h => by have := usedDL_le_boundL h; omega⟩

private noncomputable def nextPos (L : List Position) : Position :=
  let x := Nat.find (exists_not_usedCL L)
  let y := Nat.find (exists_availL L x)
  let z := Nat.find (exists_availL L y)
  (x, y, z)

private noncomputable def pref : ℕ → List Position
  | 0 => [(0, 0, 0)]
  | n + 1 => nextPos (pref n) :: pref n

private lemma pref_ne_nil (n : ℕ) : pref n ≠ [] := by
  cases n <;> simp [pref]

private noncomputable def v (n : ℕ) : Position :=
  (pref n).head (pref_ne_nil n)

private lemma v_zero : v 0 = (0, 0, 0) := rfl

private lemma v_succ (n : ℕ) : v (n + 1) = nextPos (pref n) := rfl

private lemma mem_pref_iff (n : ℕ) (p : Position) :
    p ∈ pref n ↔ ∃ i ≤ n, p = v i := by
  induction n with
  | zero =>
    simp only [pref, List.mem_singleton, Nat.le_zero, exists_eq_left, v_zero]
  | succ n ih =>
    simp only [pref, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨n + 1, le_rfl, rfl⟩
      · exact ⟨i, Nat.le_succ_of_le hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.eq_or_lt_of_le hi with rfl | hlt
      · left; rfl
      · right; exact ⟨i, Nat.lt_succ_iff.mp hlt, rfl⟩

private lemma usedCL_pref_iff (n c : ℕ) :
    usedCL (pref n) c ↔ UsedCoordinate v n c := by
  simp only [usedCL, UsedCoordinate, mem_pref_iff]
  constructor
  · rintro ⟨p, ⟨i, hi, rfl⟩, h⟩; exact ⟨i, hi, h⟩
  · rintro ⟨i, hi, h⟩; exact ⟨v i, ⟨i, hi, rfl⟩, h⟩

private lemma usedDL_pref_iff (n d : ℕ) :
    usedDL (pref n) d ↔ UsedDifference v n d := by
  simp only [usedDL, UsedDifference, mem_pref_iff]
  constructor
  · rintro ⟨p, ⟨i, hi, rfl⟩, h⟩; exact ⟨i, hi, h⟩
  · rintro ⟨i, hi, h⟩; exact ⟨v i, ⟨i, hi, rfl⟩, h⟩

private lemma v_isMex : IsMexEnumeration v := by
  refine ⟨v_zero, fun n => ?_⟩
  rw [v_succ]
  dsimp only [nextPos]
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · simp only [Set.mem_setOf_eq, ← usedCL_pref_iff]
      exact Nat.find_spec (exists_not_usedCL (pref n))
    · intro c hc
      simp only [Set.mem_setOf_eq, ← usedCL_pref_iff] at hc
      exact Nat.find_min' (exists_not_usedCL (pref n)) hc
  · constructor
    · have h := Nat.find_spec (exists_availL (pref n) (Nat.find (exists_not_usedCL (pref n))))
      exact ⟨h.1, (usedCL_pref_iff _ _).not.mp h.2.1, (usedDL_pref_iff _ _).not.mp h.2.2⟩
    · intro b hb
      exact Nat.find_min' (exists_availL (pref n) _)
        ⟨hb.1, (usedCL_pref_iff _ _).not.mpr hb.2.1, (usedDL_pref_iff _ _).not.mpr hb.2.2⟩
  · constructor
    · have h := Nat.find_spec (exists_availL (pref n)
        (Nat.find (exists_availL (pref n) (Nat.find (exists_not_usedCL (pref n))))))
      exact ⟨h.1, (usedCL_pref_iff _ _).not.mp h.2.1, (usedDL_pref_iff _ _).not.mp h.2.2⟩
    · intro b hb
      exact Nat.find_min' (exists_availL (pref n) _)
        ⟨hb.1, (usedCL_pref_iff _ _).not.mpr hb.2.1, (usedDL_pref_iff _ _).not.mpr hb.2.2⟩

private noncomputable abbrev vx (i : ℕ) : ℕ := (v i).1
private noncomputable abbrev vy (i : ℕ) : ℕ := (v i).2.1
private noncomputable abbrev vz (i : ℕ) : ℕ := (v i).2.2
private noncomputable abbrev vm (i : ℕ) : ℕ := vz i - vy i
private noncomputable abbrev vd1 (i : ℕ) : ℕ := vy i - vx i
private noncomputable abbrev vd3 (i : ℕ) : ℕ := vz i - vx i

private lemma x_isLeast (n : ℕ) : IsLeast {c | ¬ UsedCoordinate v n c} (vx (n + 1)) :=
  (v_isMex.2 n).1

private lemma y_isLeast (n : ℕ) : IsLeast {b | AvailableAfter v n (vx (n + 1)) b} (vy (n + 1)) :=
  (v_isMex.2 n).2.1

private lemma z_isLeast (n : ℕ) : IsLeast {b | AvailableAfter v n (vy (n + 1)) b} (vz (n + 1)) :=
  (v_isMex.2 n).2.2

private lemma usedCoord_mono {n₁ n₂ c : ℕ} (hle : n₁ ≤ n₂) (h : UsedCoordinate v n₁ c) :
    UsedCoordinate v n₂ c := by
  rcases h with ⟨i, hi, hc⟩
  exact ⟨i, hi.trans hle, hc⟩

private lemma usedDiff_mono {n₁ n₂ d : ℕ} (hle : n₁ ≤ n₂) (h : UsedDifference v n₁ d) :
    UsedDifference v n₂ d := by
  rcases h with ⟨i, hi, hd⟩
  exact ⟨i, hi.trans hle, hd⟩

private lemma exists_not_usedDiff (n : ℕ) : ∃ d, ¬ UsedDifference v n d := by
  refine ⟨boundL (pref n) + 1, fun h => ?_⟩
  rw [← usedDL_pref_iff] at h
  have := usedDL_le_boundL h
  omega

private lemma v_one : v 1 = (1, 2, 3) := by
  have hC0 : ∀ c, UsedCoordinate v 0 c ↔ c = 0 := by
    intro c
    simp [UsedCoordinate, v_zero]
  have hD0 : ∀ d, UsedDifference v 0 d ↔ d = 0 := by
    intro d
    simp [UsedDifference, v_zero]
  have hx1 : vx 1 = 1 := by
    have h := x_isLeast 0
    have h1 : ¬ UsedCoordinate v 0 1 := by simp [hC0]
    have hle : vx 1 ≤ 1 := h.2 h1
    have hne : vx 1 ≠ 0 := by
      have := h.1
      simpa [hC0] using this
    omega
  have hy1 : vy 1 = 2 := by
    have h := y_isLeast 0
    have h2 : AvailableAfter v 0 (vx 1) 2 := by
      refine ⟨by omega, by simp [hC0], by simp [hD0]; omega⟩
    have hle : vy 1 ≤ 2 := h.2 h2
    have hlt : vx 1 < vy 1 := h.1.1
    omega
  have hz1 : vz 1 = 3 := by
    have h := z_isLeast 0
    have h3 : AvailableAfter v 0 (vy 1) 3 := by
      refine ⟨by omega, by simp [hC0], by simp [hD0]; omega⟩
    have hle : vz 1 ≤ 3 := h.2 h3
    have hlt : vy 1 < vz 1 := h.1.1
    omega
  ext <;> [exact hx1; exact hy1; exact hz1]

private structure StepInv (i : ℕ) : Prop where
  xy : vx i < vy i
  yz : vy i < vz i
  m_least : IsLeast {d | ¬ UsedDifference v (i - 1) d} (vm i)
  y_lo : vx i + vm i ≤ vy i
  y_hi : vy i ≤ vx i + vm i + 2
  gap2 : vy i = vx i + vm i + 2 → UsedDifference v (i - 1) (vm i + 1)
  x_step : 2 ≤ i → vx (i - 1) + 1 ≤ vx i
  y_step : 2 ≤ i → vy (i - 1) + 2 ≤ vy i
  z_step : 2 ≤ i → vz (i - 1) + 3 ≤ vz i
  m_step : 2 ≤ i → vm (i - 1) + 1 ≤ vm i
  d1_lt_m : 2 ≤ i → vd1 (i - 1) < vm i
  d3_step : 2 ≤ i → vd3 (i - 1) + 2 ≤ vd3 i

private lemma stepInv_one : StepInv 1 := by
  have hv1 := v_one
  have hx1 : vx 1 = 1 := by simp [vx, hv1]
  have hy1 : vy 1 = 2 := by simp [vy, hv1]
  have hz1 : vz 1 = 3 := by simp [vz, hv1]
  have hm1 : vm 1 = 1 := by simp [vm, hy1, hz1]
  refine ⟨by omega, by omega, ?_, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega⟩
  rw [hm1]
  refine ⟨?_, ?_⟩
  · simp [UsedDifference, v_zero]
  · intro d hd
    simp [UsedDifference, v_zero] at hd
    omega

private lemma step_le_of_lt {f : ℕ → ℕ} {c n : ℕ}
    (hstep : ∀ i, 2 ≤ i → i ≤ n → f (i - 1) + c ≤ f i)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n) :
    f i + c * (j - i) ≤ f j := by
  induction j with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | hlt
    · have hs := hstep (i + 1) (by omega) hj
      rw [Nat.add_sub_cancel] at hs
      rw [Nat.add_sub_cancel_left, mul_one]
      exact hs
    · have hk := ih hlt (by omega)
      have hs := hstep (k + 1) (by omega) hj
      rw [Nat.add_sub_cancel] at hs
      have hsub : k + 1 - i = (k - i) + 1 := by omega
      rw [hsub, mul_add, mul_one]
      omega

private lemma stepInv_all (n : ℕ) (hn : 1 ≤ n) : StepInv n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_or_lt_of_le hn with rfl | hgt
    · exact stepInv_one
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      change StepInv (k + 1)
      have hk1 : 1 ≤ k := by omega
      have hinv : ∀ i, 1 ≤ i → i ≤ k → StepInv i := fun i hi hik =>
        ih i (by omega) hi
      have hinvk := hinv k hk1 le_rfl
      -- Strict monotonicity / spacing up to k
      have hx_lt : ∀ {i j}, 1 ≤ i → i < j → j ≤ k → vx i + 1 ≤ vx j := fun hi hij hj => by
        have := step_le_of_lt (fun r hr1 hr2 => (hinv r (by omega) hr2).x_step hr1) hi hij hj
        omega
      have hy_lt : ∀ {i j}, 1 ≤ i → i < j → j ≤ k → vy i + 2 ≤ vy j := fun hi hij hj => by
        have := step_le_of_lt (fun r hr1 hr2 => (hinv r (by omega) hr2).y_step hr1) hi hij hj
        omega
      have hz_lt : ∀ {i j}, 1 ≤ i → i < j → j ≤ k → vz i + 3 ≤ vz j := fun hi hij hj => by
        have := step_le_of_lt (fun r hr1 hr2 => (hinv r (by omega) hr2).z_step hr1) hi hij hj
        omega
      have hm_lt : ∀ {i j}, 1 ≤ i → i < j → j ≤ k → vm i + 1 ≤ vm j := fun hi hij hj => by
        have := step_le_of_lt (fun r hr1 hr2 => (hinv r (by omega) hr2).m_step hr1) hi hij hj
        omega
      have hd3_lt : ∀ {i j}, 1 ≤ i → i < j → j ≤ k → vd3 i + 2 ≤ vd3 j := fun hi hij hj => by
        have := step_le_of_lt (fun r hr1 hr2 => (hinv r (by omega) hr2).d3_step hr1) hi hij hj
        omega
      -- Let M = mex(UsedDifference v k)
      letI := Classical.decPred (fun d => ¬ UsedDifference v k d)
      let M := Nat.find (exists_not_usedDiff k)
      have hM_not : ¬ UsedDifference v k M := Nat.find_spec (exists_not_usedDiff k)
      have hM_min : ∀ d, ¬ UsedDifference v k d → M ≤ d := fun d hd =>
        Nat.find_min' (exists_not_usedDiff k) hd
      have hM_least : IsLeast {d | ¬ UsedDifference v k d} M := ⟨hM_not, hM_min⟩
      -- 1. x (k + 1) >= x k + 1
      have hx_step : vx k + 1 ≤ vx (k + 1) := by
        by_contra hlt
        push_neg at hlt
        have hnot := (x_isLeast k).1
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with heq | hlt'
        · exact hnot ⟨k, le_rfl, Or.inl heq⟩
        · have : UsedCoordinate v (k - 1) (vx (k + 1)) := by
            by_contra hnc
            have hle := (x_isLeast (k - 1)).2 hnc
            have hkk : k - 1 + 1 = k := by omega
            rw [hkk] at hle
            omega
          exact hnot (usedCoord_mono (by omega) this)
      -- 2. M >= vm k + 1, and stronger bounds based on vy k - (vx k + vm k)
      have hm_le_M : vm k + 1 ≤ M := by
        by_contra hlt
        push_neg at hlt
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with heq | hlt'
        · exact hM_not ⟨k, le_rfl, Or.inr (Or.inl heq)⟩
        · have : UsedDifference v (k - 1) M := by
            by_contra hnd
            have hle := hinvk.m_least.2 hnd
            omega
          exact hM_not (usedDiff_mono (by omega) this)
      have hM_gap1 : vy k = vx k + vm k + 1 → vm k + 2 ≤ M := by
        intro hgap
        by_contra hlt
        push_neg at hlt
        have hMeq : M = vm k + 1 := by omega
        exact hM_not ⟨k, le_rfl, Or.inl (by simp only [vx, vy] at hgap; omega)⟩
      have hM_gap2 : vy k = vx k + vm k + 2 → vm k + 3 ≤ M := by
        intro hgap
        have hD1 : UsedDifference v k (vm k + 1) :=
          usedDiff_mono (by omega) (hinvk.gap2 hgap)
        have hD2 : UsedDifference v k (vm k + 2) :=
          ⟨k, le_rfl, Or.inl (by simp only [vx, vy] at hgap; omega)⟩
        by_contra hlt
        push_neg at hlt
        have : M = vm k + 1 ∨ M = vm k + 2 := by omega
        rcases this with h | h
        · exact hM_not (h.symm ▸ hD1)
        · exact hM_not (h.symm ▸ hD2)
      have hd1k_lt_M : vd1 k < M := by
        have hlo := hinvk.y_lo
        have hhi := hinvk.y_hi
        have : vy k = vx k + vm k ∨ vy k = vx k + vm k + 1 ∨ vy k = vx k + vm k + 2 := by omega
        rcases this with h | h | h
        · simp only [vd1]; omega
        · have := hM_gap1 h; simp only [vd1]; omega
        · have := hM_gap2 h; simp only [vd1]; omega
      have hyk_le_xM : vy k + 2 ≤ vx (k + 1) + M := by
        have hlo := hinvk.y_lo
        have hhi := hinvk.y_hi
        have : vy k = vx k + vm k ∨ vy k = vx k + vm k + 1 ∨ vy k = vx k + vm k + 2 := by omega
        rcases this with h | h | h
        · omega
        · have := hM_gap1 h; omega
        · have := hM_gap2 h; omega
      have hd3k_le_2M : vd3 k + 2 ≤ 2 * M := by
        have hlo := hinvk.y_lo
        have hhi := hinvk.y_hi
        have hxy := hinvk.xy
        have hyz := hinvk.yz
        have : vy k = vx k + vm k ∨ vy k = vx k + vm k + 1 ∨ vy k = vx k + vm k + 2 := by omega
        rcases this with h | h | h
        · simp only [vd3, vm] at *; omega
        · have := hM_gap1 h; simp only [vd3, vm] at *; omega
        · have := hM_gap2 h; simp only [vd3, vm] at *; omega
      -- 3. UsedCoordinate v k above vy k must be vz i (1 <= i <= k), spaced by >= 3
      have hC_above_y : ∀ c, vy k < c → UsedCoordinate v k c → ∃ i, 1 ≤ i ∧ i ≤ k ∧ c = vz i := by
        intro c hc ⟨i, hik, hci⟩
        rcases Nat.eq_zero_or_pos i with rfl | hipos
        · have : c = 0 := by rcases hci with rfl | rfl | rfl <;> simp [v_zero]
          have : 0 < vy k := by
            rcases Nat.eq_or_lt_of_le hk1 with rfl | hlt
            · simp [vy, v_one]
            · have := hy_lt le_rfl hlt le_rfl; have h1 : vy 1 = 2 := by simp [vy, v_one]
              omega
          omega
        · have hinvi := hinv i hipos hik
          have hyi_le : vy i ≤ vy k := by
            rcases Nat.eq_or_lt_of_le hik with rfl | hlt
            · exact le_rfl
            · have := hy_lt hipos hlt le_rfl; omega
          have hxi_lt : vx i < vy k := lt_of_lt_of_le hinvi.xy hyi_le
          rcases hci with rfl | rfl | rfl
          · exact absurd hc (not_lt.mpr hxi_lt.le)
          · exact absurd hc (not_lt.mpr hyi_le)
          · exact ⟨i, hipos, hik, rfl⟩
      have hC_gap3 : ∀ {c₁ c₂}, vy k < c₁ → c₁ < c₂ →
          UsedCoordinate v k c₁ → UsedCoordinate v k c₂ → c₁ + 3 ≤ c₂ := by
        intro c₁ c₂ hc₁ hlt h1 h2
        obtain ⟨i, hi1, hik, rfl⟩ := hC_above_y c₁ hc₁ h1
        obtain ⟨j, hj1, hjk, rfl⟩ := hC_above_y c₂ (lt_trans hc₁ hlt) h2
        have hij : i < j := by
          by_contra hge
          push_neg at hge
          rcases Nat.eq_or_lt_of_le hge with rfl | hji
          · omega
          · have := hz_lt hj1 hji hik; omega
        exact hz_lt hi1 hij hjk
      -- 4. UsedDifference v k at >= M must be vd3 i (1 <= i <= k), spaced by >= 2
      have hD_above_M : ∀ d, M ≤ d → UsedDifference v k d → ∃ i, 1 ≤ i ∧ i ≤ k ∧ d = vd3 i := by
        intro d hd ⟨i, hik, hdi⟩
        rcases Nat.eq_zero_or_pos i with rfl | hipos
        · have : d = 0 := by rcases hdi with rfl | rfl | rfl <;> simp [v_zero]
          have : 1 ≤ vm k := by
            rcases Nat.eq_or_lt_of_le hk1 with rfl | hlt
            · simp [vm, vy, vz, v_one]
            · have := hm_lt le_rfl hlt le_rfl; have h1 : vm 1 = 1 := by simp [vm, vy, vz, v_one]
              omega
          omega
        · have hmi_lt : vm i < M := by
            rcases Nat.eq_or_lt_of_le hik with rfl | hlt
            · omega
            · have := hm_lt hipos hlt le_rfl; omega
          have hd1i_lt : vd1 i < M := by
            rcases Nat.eq_or_lt_of_le hik with rfl | hlt
            · exact hd1k_lt_M
            · have h1 := (hinv (i + 1) (by omega) hlt).d1_lt_m (by omega)
              have hsub : i + 1 - 1 = i := by omega
              rw [hsub] at h1
              have h2 : vm (i + 1) ≤ vm k := by
                rcases Nat.eq_or_lt_of_le (show i + 1 ≤ k by omega) with heq | hlt'
                · rw [heq]
                · have := hm_lt (by omega) hlt' le_rfl; omega
              omega
          rcases hdi with rfl | rfl | rfl
          · exact absurd hd1i_lt (not_lt.mpr hd)
          · exact absurd hmi_lt (not_lt.mpr hd)
          · exact ⟨i, hipos, hik, rfl⟩
      have hD_gap2 : ∀ {d₁ d₂}, M ≤ d₁ → d₁ < d₂ →
          UsedDifference v k d₁ → UsedDifference v k d₂ → d₁ + 2 ≤ d₂ := by
        intro d₁ d₂ hd₁ hlt h1 h2
        obtain ⟨i, hi1, hik, rfl⟩ := hD_above_M d₁ hd₁ h1
        obtain ⟨j, hj1, hjk, rfl⟩ := hD_above_M d₂ (lt_of_le_of_lt hd₁ hlt).le h2
        have hij : i < j := by
          by_contra hge
          push_neg at hge
          rcases Nat.eq_or_lt_of_le hge with rfl | hji
          · omega
          · have := hd3_lt hj1 hji hik; omega
        exact hd3_lt hi1 hij hjk
      -- 5. Bounds on y (k + 1)
      have hM_pos : 1 ≤ M := by
        have : 1 ≤ vm k := by
          rcases Nat.eq_or_lt_of_le hk1 with rfl | hlt
          · simp [vm, vy, vz, v_one]
          · have := hm_lt le_rfl hlt le_rfl; have h1 : vm 1 = 1 := by simp [vm, vy, vz, v_one]
            omega
        omega
      have hy_lo : vx (k + 1) + M ≤ vy (k + 1) := by
        have hyA := (y_isLeast k).1
        have hMle := hM_min (vy (k + 1) - vx (k + 1)) hyA.2.2
        have hxy := hyA.1
        omega
      have hy_hi_and_gap2 : vy (k + 1) ≤ vx (k + 1) + M + 2 ∧
          (vy (k + 1) = vx (k + 1) + M + 2 → UsedDifference v k (M + 1)) := by
        by_cases hC0 : UsedCoordinate v k (vx (k + 1) + M)
        · have hC1 : ¬ UsedCoordinate v k (vx (k + 1) + M + 1) := fun h1 => by
            have := hC_gap3 (by omega) (by omega) hC0 h1; omega
          have hC2 : ¬ UsedCoordinate v k (vx (k + 1) + M + 2) := fun h2 => by
            have := hC_gap3 (by omega) (by omega) hC0 h2; omega
          by_cases hD1 : UsedDifference v k (M + 1)
          · have hD2 : ¬ UsedDifference v k (M + 2) := fun h2 => by
              have := hD_gap2 (by omega) (by omega) hD1 h2; omega
            have hav2 : AvailableAfter v k (vx (k + 1)) (vx (k + 1) + M + 2) :=
              ⟨by omega, hC2, by simpa [show vx (k + 1) + M + 2 - vx (k + 1) = M + 2 by omega] using hD2⟩
            exact ⟨(y_isLeast k).2 hav2, fun _ => hD1⟩
          · have hav1 : AvailableAfter v k (vx (k + 1)) (vx (k + 1) + M + 1) :=
              ⟨by omega, hC1, by simpa [show vx (k + 1) + M + 1 - vx (k + 1) = M + 1 by omega] using hD1⟩
            have hle1 := (y_isLeast k).2 hav1
            exact ⟨by omega, fun heq => by omega⟩
        · have hav0 : AvailableAfter v k (vx (k + 1)) (vx (k + 1) + M) :=
            ⟨by omega, hC0, by simpa [show vx (k + 1) + M - vx (k + 1) = M by omega] using hM_not⟩
          have hle0 := (y_isLeast k).2 hav0
          exact ⟨by omega, fun heq => by omega⟩
      -- 6. Determine z (k + 1) = vy (k + 1) + M
      have hy_step : vy k + 2 ≤ vy (k + 1) := le_trans hyk_le_xM hy_lo
      have hzk_lt : vz k + 3 ≤ vy (k + 1) + M := by
        have hyzk := hinvk.yz
        simp only [vm] at hm_le_M
        omega
      have hC_le_zk : ∀ c, UsedCoordinate v k c → c ≤ vz k := by
        intro c ⟨i, hik, hci⟩
        rcases Nat.eq_zero_or_pos i with rfl | hipos
        · rcases hci with rfl | rfl | rfl <;> simp [v_zero]
        · have hinvi := hinv i hipos hik
          have hzi_le : vz i ≤ vz k := by
            rcases Nat.eq_or_lt_of_le hik with rfl | hlt
            · exact le_rfl
            · have := hz_lt hipos hlt le_rfl; omega
          have hxyi := hinvi.xy
          have hyzi := hinvi.yz
          rcases hci with rfl | rfl | rfl
          · exact le_trans (lt_trans hxyi hyzi).le hzi_le
          · exact le_trans hyzi.le hzi_le
          · exact hzi_le
      have hz_eq : vz (k + 1) = vy (k + 1) + M := by
        have hav : AvailableAfter v k (vy (k + 1)) (vy (k + 1) + M) :=
          ⟨by omega,
            fun hc => by have := hC_le_zk _ hc; omega,
            by simpa [Nat.add_sub_cancel_left] using hM_not⟩
        have hle := (z_isLeast k).2 hav
        have hzA := (z_isLeast k).1
        have hge := hM_min (vz (k + 1) - vy (k + 1)) hzA.2.2
        have hyz := hzA.1
        omega
      have hm_eq : vm (k + 1) = M := by
        simp only [vm, hz_eq]
        omega
      refine ⟨by omega, by omega, ?_, by omega, by omega, ?_,
        fun _ => by simpa using hx_step,
        fun _ => by simpa using hy_step,
        fun _ => by simpa [hz_eq] using hzk_lt,
        fun _ => by simpa [hm_eq] using hm_le_M,
        fun _ => by simpa [hm_eq] using hd1k_lt_M,
        fun _ => ?_⟩
      · simpa [hm_eq] using hM_least
      · intro heq
        simpa [hm_eq] using hy_hi_and_gap2.2 (by simpa [hm_eq] using heq)
      · change vd3 k + 2 ≤ vd3 (k + 1)
        simp only [vd3] at hd3k_le_2M ⊢
        have : vx (k + 1) + 2 * M ≤ vz (k + 1) := by omega
        omega

-- Consequences of StepInv for all n >= 1

private lemma vx_lt_of_lt {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : vx i < vx j := by
  have := step_le_of_lt (fun r hr1 _ => (stepInv_all r (by omega)).x_step hr1) hi hij le_rfl
  omega

private lemma vy_lt_of_lt {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : vy i < vy j := by
  have := step_le_of_lt (fun r hr1 _ => (stepInv_all r (by omega)).y_step hr1) hi hij le_rfl
  omega

private lemma vz_lt_of_lt {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : vz i < vz j := by
  have := step_le_of_lt (fun r hr1 _ => (stepInv_all r (by omega)).z_step hr1) hi hij le_rfl
  omega

private lemma vm_lt_of_lt {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : vm i < vm j := by
  have := step_le_of_lt (fun r hr1 _ => (stepInv_all r (by omega)).m_step hr1) hi hij le_rfl
  omega

private lemma vd3_lt_of_lt {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : vd3 i < vd3 j := by
  have := step_le_of_lt (fun r hr1 _ => (stepInv_all r (by omega)).d3_step hr1) hi hij le_rfl
  omega

private lemma n_le_vx (n : ℕ) (hn : 1 ≤ n) : n ≤ vx n := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hlt
  · simp [vx, v_one]
  · have := step_le_of_lt (fun r hr1 _ => (stepInv_all r (by omega)).x_step hr1) le_rfl hlt le_rfl
    have h1 : vx 1 = 1 := by simp [vx, v_one]
    omega

private lemma n_le_vm (n : ℕ) (hn : 1 ≤ n) : n ≤ vm n := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hlt
  · simp [vm, vy, vz, v_one]
  · have := step_le_of_lt (fun r hr1 _ => (stepInv_all r (by omega)).m_step hr1) le_rfl hlt le_rfl
    have h1 : vm 1 = 1 := by simp [vm, vy, vz, v_one]
    omega

private lemma vx_le_three_mul (n : ℕ) (hn : 1 ≤ n) : vx n ≤ 3 * n := by
  let S : Finset ℕ := {0} ∪ ((Icc 1 (n - 1)).image vx) ∪ ((Icc 1 (n - 1)).image vy) ∪
    ((Icc 1 (n - 1)).image vz)
  have hS_card : S.card ≤ 3 * n - 2 := by
    have h1 := card_union_le ({0} ∪ ((Icc 1 (n - 1)).image vx) ∪ ((Icc 1 (n - 1)).image vy))
      ((Icc 1 (n - 1)).image vz)
    have h2 := card_union_le ({0} ∪ ((Icc 1 (n - 1)).image vx)) ((Icc 1 (n - 1)).image vy)
    have h3 := card_union_le ({0} : Finset ℕ) ((Icc 1 (n - 1)).image vx)
    have hI : (Icc 1 (n - 1)).card = n - 1 := by simp [Nat.card_Icc]
    have hx : ((Icc 1 (n - 1)).image vx).card ≤ n - 1 := card_image_le.trans hI.le
    have hy : ((Icc 1 (n - 1)).image vy).card ≤ n - 1 := card_image_le.trans hI.le
    have hz : ((Icc 1 (n - 1)).image vz).card ≤ n - 1 := card_image_le.trans hI.le
    simp only [card_singleton] at h3
    dsimp only [S]
    omega
  have hsub : Finset.range (vx n) ⊆ S := by
    intro c hc
    have hlt : c < vx n := mem_range.mp hc
    have hC : UsedCoordinate v (n - 1) c := by
      by_contra hnc
      have hle := (x_isLeast (n - 1)).2 hnc
      have hnn : n - 1 + 1 = n := by omega
      rw [hnn] at hle
      omega
    rcases hC with ⟨i, hi, hci⟩
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · have : c = 0 := by rcases hci with rfl | rfl | rfl <;> simp [v_zero]
      subst this
      exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_singleton_self 0)))
    · have hi' : i ∈ Icc 1 (n - 1) := mem_Icc.mpr ⟨hipos, hi⟩
      rcases hci with rfl | rfl | rfl
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hi')))
      · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hi'))
      · exact mem_union_right _ (mem_image_of_mem _ hi')
  have hle := card_le_card hsub
  rw [card_range] at hle
  omega

private lemma vm_le_four_mul (n : ℕ) (hn : 1 ≤ n) : vm n ≤ 4 * n := by
  let S : Finset ℕ := {0} ∪ ((Icc 1 (n - 1)).image vd1) ∪ ((Icc 1 (n - 1)).image vm) ∪
    ((Icc 1 (n - 1)).image vd3)
  have hS_card : S.card ≤ 3 * n - 2 := by
    have h1 := card_union_le ({0} ∪ ((Icc 1 (n - 1)).image vd1) ∪ ((Icc 1 (n - 1)).image vm))
      ((Icc 1 (n - 1)).image vd3)
    have h2 := card_union_le ({0} ∪ ((Icc 1 (n - 1)).image vd1)) ((Icc 1 (n - 1)).image vm)
    have h3 := card_union_le ({0} : Finset ℕ) ((Icc 1 (n - 1)).image vd1)
    have hI : (Icc 1 (n - 1)).card = n - 1 := by simp [Nat.card_Icc]
    have h1' : ((Icc 1 (n - 1)).image vd1).card ≤ n - 1 := card_image_le.trans hI.le
    have h2' : ((Icc 1 (n - 1)).image vm).card ≤ n - 1 := card_image_le.trans hI.le
    have h3' : ((Icc 1 (n - 1)).image vd3).card ≤ n - 1 := card_image_le.trans hI.le
    simp only [card_singleton] at h3
    dsimp only [S]
    omega
  have hsub : Finset.range (vm n) ⊆ S := by
    intro d hd
    have hlt : d < vm n := mem_range.mp hd
    have hD : UsedDifference v (n - 1) d := by
      by_contra hnd
      have hle := (stepInv_all n hn).m_least.2 hnd
      omega
    rcases hD with ⟨i, hi, hdi⟩
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · have : d = 0 := by rcases hdi with rfl | rfl | rfl <;> simp [v_zero]
      subst this
      exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_singleton_self 0)))
    · have hi' : i ∈ Icc 1 (n - 1) := mem_Icc.mpr ⟨hipos, hi⟩
      rcases hdi with rfl | rfl | rfl
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hi')))
      · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hi'))
      · exact mem_union_right _ (mem_image_of_mem _ hi')
  have hle := card_le_card hsub
  rw [card_range] at hle
  omega

-- Disjointness of coordinates for i, j >= 1
private lemma vx_ne_vy {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) : vx i ≠ vy j := by
  intro heq
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hnot := (y_isLeast (j - 1)).1.2.1
    have hjj : j - 1 + 1 = j := by omega
    rw [hjj] at hnot
    exact hnot ⟨i, by omega, Or.inl heq.symm⟩
  · exact (stepInv_all i hi).xy.ne heq
  · have hnot := (x_isLeast (i - 1)).1
    have hii : i - 1 + 1 = i := by omega
    rw [hii] at hnot
    exact hnot ⟨j, by omega, Or.inr (Or.inl heq)⟩

private lemma vx_ne_vz {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) : vx i ≠ vz j := by
  intro heq
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hnot := (z_isLeast (j - 1)).1.2.1
    have hjj : j - 1 + 1 = j := by omega
    rw [hjj] at hnot
    exact hnot ⟨i, by omega, Or.inl heq.symm⟩
  · have hinv := stepInv_all i hi
    exact (lt_trans hinv.xy hinv.yz).ne heq
  · have hnot := (x_isLeast (i - 1)).1
    have hii : i - 1 + 1 = i := by omega
    rw [hii] at hnot
    exact hnot ⟨j, by omega, Or.inr (Or.inr heq)⟩

private lemma vy_ne_vz {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) : vy i ≠ vz j := by
  intro heq
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hnot := (z_isLeast (j - 1)).1.2.1
    have hjj : j - 1 + 1 = j := by omega
    rw [hjj] at hnot
    exact hnot ⟨i, by omega, Or.inr (Or.inl heq.symm)⟩
  · exact (stepInv_all i hi).yz.ne heq
  · have hnot := (y_isLeast (i - 1)).1.2.1
    have hii : i - 1 + 1 = i := by omega
    rw [hii] at hnot
    exact hnot ⟨j, by omega, Or.inr (Or.inr heq)⟩

private lemma vx_counting (n : ℕ) (hn : 1 ≤ n) :
    vx n = n + ((Icc 1 (vx n)).filter fun i ↦ vy i ≤ vx n).card +
      ((Icc 1 (vx n)).filter fun i ↦ vz i ≤ vx n).card := by
  let SX := (Icc 1 n).image vx
  let SY := ((Icc 1 (vx n)).filter fun i ↦ vy i ≤ vx n).image vy
  let SZ := ((Icc 1 (vx n)).filter fun i ↦ vz i ≤ vx n).image vz
  have hEq : Icc 1 (vx n) = SX ∪ SY ∪ SZ := by
    ext c
    simp only [mem_Icc, mem_union, mem_image, mem_filter, SX, SY, SZ]
    constructor
    · rintro ⟨hc1, hcle⟩
      rcases Nat.eq_or_lt_of_le hcle with rfl | hclt
      · left; left; exact ⟨n, ⟨hn, le_rfl⟩, rfl⟩
      · have hC : UsedCoordinate v (n - 1) c := by
          by_contra hnc
          have hle := (x_isLeast (n - 1)).2 hnc
          have hnn : n - 1 + 1 = n := by omega
          rw [hnn] at hle
          omega
        rcases hC with ⟨i, hi, hci⟩
        rcases Nat.eq_zero_or_pos i with rfl | hipos
        · have : c = 0 := by rcases hci with rfl | rfl | rfl <;> simp [v_zero]
          omega
        · have hi_le_xn : i ≤ vx n := (n_le_vx i hipos).trans (by
            rcases hci with rfl | rfl | rfl
            · exact hcle
            · exact (stepInv_all i hipos).xy.le.trans hcle
            · exact ((stepInv_all i hipos).xy.trans (stepInv_all i hipos).yz).le.trans hcle)
          rcases hci with rfl | rfl | rfl
          · left; left; exact ⟨i, ⟨hipos, by omega⟩, rfl⟩
          · left; right; exact ⟨i, ⟨⟨hipos, hi_le_xn⟩, hcle⟩, rfl⟩
          · right; exact ⟨i, ⟨⟨hipos, hi_le_xn⟩, hcle⟩, rfl⟩
    · rintro ((⟨i, ⟨hi1, hin⟩, rfl⟩ | ⟨i, ⟨⟨hi1, _⟩, hle⟩, rfl⟩) | ⟨i, ⟨⟨hi1, _⟩, hle⟩, rfl⟩)
      · refine ⟨(n_le_vx i hi1).trans' hi1, ?_⟩
        rcases Nat.eq_or_lt_of_le hin with rfl | hlt
        · exact le_rfl
        · exact (vx_lt_of_lt hi1 hlt).le
      · exact ⟨(n_le_vx i hi1).trans' hi1 |>.trans (stepInv_all i hi1).xy.le, hle⟩
      · exact ⟨(n_le_vx i hi1).trans' hi1 |>.trans
          ((stepInv_all i hi1).xy.trans (stepInv_all i hi1).yz).le, hle⟩
  have hXY : Disjoint SX SY := by
    rw [disjoint_left]
    intro c hcX hcY
    rcases mem_image.mp hcX with ⟨i, hi, rfl⟩
    rcases mem_image.mp hcY with ⟨j, hj, heq⟩
    exact vx_ne_vy (mem_Icc.mp hi).1 (mem_Icc.mp (mem_filter.mp hj).1).1 heq.symm
  have hXZ : Disjoint SX SZ := by
    rw [disjoint_left]
    intro c hcX hcZ
    rcases mem_image.mp hcX with ⟨i, hi, rfl⟩
    rcases mem_image.mp hcZ with ⟨j, hj, heq⟩
    exact vx_ne_vz (mem_Icc.mp hi).1 (mem_Icc.mp (mem_filter.mp hj).1).1 heq.symm
  have hYZ : Disjoint SY SZ := by
    rw [disjoint_left]
    intro c hcY hcZ
    rcases mem_image.mp hcY with ⟨i, hi, rfl⟩
    rcases mem_image.mp hcZ with ⟨j, hj, heq⟩
    exact vy_ne_vz (mem_Icc.mp (mem_filter.mp hi).1).1 (mem_Icc.mp (mem_filter.mp hj).1).1 heq.symm
  have hcard : (Icc 1 (vx n)).card = SX.card + SY.card + SZ.card := by
    rw [hEq, card_union_of_disjoint (disjoint_union_left.mpr ⟨hXZ, hYZ⟩),
      card_union_of_disjoint hXY]
  rw [Nat.card_Icc] at hcard
  have hSX : SX.card = n := by
    rw [card_image_of_injOn (fun a ha b hb hab => by
      rcases lt_trichotomy a b with h | rfl | h
      · exact absurd hab (vx_lt_of_lt (mem_Icc.mp ha).1 h).ne
      · rfl
      · exact absurd hab.symm (vx_lt_of_lt (mem_Icc.mp hb).1 h).ne), Nat.card_Icc]
    omega
  have hSY : SY.card = ((Icc 1 (vx n)).filter fun i ↦ vy i ≤ vx n).card :=
    card_image_of_injOn (fun a ha b hb hab => by
      rcases lt_trichotomy a b with h | rfl | h
      · exact absurd hab (vy_lt_of_lt (mem_Icc.mp (mem_filter.mp ha).1).1 h).ne
      · rfl
      · exact absurd hab.symm (vy_lt_of_lt (mem_Icc.mp (mem_filter.mp hb).1).1 h).ne)
  have hSZ : SZ.card = ((Icc 1 (vx n)).filter fun i ↦ vz i ≤ vx n).card :=
    card_image_of_injOn (fun a ha b hb hab => by
      rcases lt_trichotomy a b with h | rfl | h
      · exact absurd hab (vz_lt_of_lt (mem_Icc.mp (mem_filter.mp ha).1).1 h).ne
      · rfl
      · exact absurd hab.symm (vz_lt_of_lt (mem_Icc.mp (mem_filter.mp hb).1).1 h).ne)
  have hxn1 : 1 ≤ vx n := hn.trans (n_le_vx n hn)
  omega

-- Disjointness of differences for i, j >= 1
private lemma vd1_gt_ne_vm {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hgt : vm i < vd1 i) :
    vd1 i ≠ vm j := by
  intro heq
  rcases lt_trichotomy i j with hlt | rfl | hgt'
  · have hnot := (stepInv_all j hj).m_least.1
    exact hnot ⟨i, by omega, Or.inl heq.symm⟩
  · omega
  · have hnot := (y_isLeast (i - 1)).1.2.2
    have hii : i - 1 + 1 = i := by omega
    rw [hii] at hnot
    exact hnot ⟨j, by omega, Or.inr (Or.inl heq)⟩

private lemma vd1_gt_inj {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hgt1 : vm i < vd1 i) (hgt2 : vm j < vd1 j) (heq : vd1 i = vd1 j) : i = j := by
  rcases lt_trichotomy i j with hlt | rfl | hgt'
  · have hnot := (y_isLeast (j - 1)).1.2.2
    have hjj : j - 1 + 1 = j := by omega
    rw [hjj] at hnot
    exact absurd ⟨i, by omega, Or.inl heq.symm⟩ hnot
  · rfl
  · have hnot := (y_isLeast (i - 1)).1.2.2
    have hii : i - 1 + 1 = i := by omega
    rw [hii] at hnot
    exact absurd ⟨j, by omega, Or.inl heq⟩ hnot

private lemma vm_ne_vd3 {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) : vm i ≠ vd3 j := by
  intro heq
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hm_lt := vm_lt_of_lt hi hlt
    have hinvj := stepInv_all j hj
    have h1 : vm j ≤ vd1 j := by have := hinvj.y_lo; simp only [vd1]; omega
    have h2 : vd3 j = vd1 j + vm j := by
      have := hinvj.xy; have := hinvj.yz; simp only [vd3, vd1, vm]; omega
    omega
  · have hinvi := stepInv_all i hi
    have h1 : vm i ≤ vd1 i := by have := hinvi.y_lo; simp only [vd1]; omega
    have h2 : vd3 i = vd1 i + vm i := by
      have := hinvi.xy; have := hinvi.yz; simp only [vd3, vd1, vm]; omega
    have h3 : 1 ≤ vm i := hi.trans (n_le_vm i hi)
    omega
  · have hnot := (stepInv_all i hi).m_least.1
    exact hnot ⟨j, by omega, Or.inr (Or.inr heq)⟩

private lemma vd1_gt_ne_vd3 {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hgt : vm i < vd1 i) :
    vd1 i ≠ vd3 j := by
  intro heq
  rcases lt_trichotomy i j with hlt | rfl | hgt'
  · have hd1_lt : vd1 i < vm j := by
      have h1 := (stepInv_all (i + 1) (by omega)).d1_lt_m (by omega)
      have hsub : i + 1 - 1 = i := by omega
      rw [hsub] at h1
      rcases Nat.eq_or_lt_of_le hlt with rfl | hlt'
      · exact h1
      · exact h1.trans (vm_lt_of_lt (by omega) hlt')
    have hinvj := stepInv_all j hj
    have h2 : vm j ≤ vd3 j := by
      have := hinvj.xy; have := hinvj.yz; simp only [vd3, vm]; omega
    omega
  · have hinvi := stepInv_all i hi
    have h2 : vd3 i = vd1 i + vm i := by
      have := hinvi.xy; have := hinvi.yz; simp only [vd3, vd1, vm]; omega
    have h3 : 1 ≤ vm i := hi.trans (n_le_vm i hi)
    omega
  · have hnot := (y_isLeast (i - 1)).1.2.2
    have hii : i - 1 + 1 = i := by omega
    rw [hii] at hnot
    exact hnot ⟨j, by omega, Or.inr (Or.inr heq)⟩

private lemma vm_counting_bounds (n : ℕ) (hn : 1 ≤ n) :
    let Q := ((Icc 1 n).filter fun i ↦ vm i < vy i - vx i).card
    let B := ((Icc 1 (vm n)).filter fun i ↦ 2 * vm i ≤ vm n).card
    vm n ≤ n + Q + B ∧ n + Q + B ≤ vm n + 3 := by
  intro Q B
  let SM := (Icc 1 (n - 1)).image vm
  let SQ := ((Icc 1 (n - 1)).filter fun i ↦ vm i < vd1 i).image vd1
  let S3 := ((Icc 1 (n - 1)).filter fun i ↦ vd3 i < vm n).image vd3
  have hEq : Icc 1 (vm n - 1) = SM ∪ SQ ∪ S3 := by
    ext d
    simp only [mem_Icc, mem_union, mem_image, mem_filter, SM, SQ, S3]
    constructor
    · rintro ⟨hd1, hdle⟩
      have hdlt : d < vm n := by
        have : 1 ≤ vm n := hn.trans (n_le_vm n hn)
        omega
      have hD : UsedDifference v (n - 1) d := by
        by_contra hnd
        have hle := (stepInv_all n hn).m_least.2 hnd
        omega
      rcases hD with ⟨i, hi, hdi⟩
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · have : d = 0 := by rcases hdi with rfl | rfl | rfl <;> simp [v_zero]
        omega
      · rcases hdi with rfl | rfl | rfl
        · by_cases hlt : vm i < vd1 i
          · left; right; exact ⟨i, ⟨⟨hipos, hi⟩, hlt⟩, rfl⟩
          · have heq : vd1 i = vm i := by
              have := (stepInv_all i hipos).y_lo
              simp only [vd1] at hlt ⊢; omega
            left; left; exact ⟨i, ⟨hipos, hi⟩, heq.symm⟩
        · left; left; exact ⟨i, ⟨hipos, hi⟩, rfl⟩
        · right; exact ⟨i, ⟨⟨hipos, hi⟩, hdlt⟩, rfl⟩
    · rintro ((⟨i, ⟨hi1, hin⟩, rfl⟩ | ⟨i, ⟨⟨hi1, hin⟩, hgt⟩, rfl⟩) | ⟨i, ⟨⟨hi1, hin⟩, hlt⟩, rfl⟩)
      · have hm_lt := vm_lt_of_lt hi1 (by omega : i < n)
        exact ⟨hi1.trans (n_le_vm i hi1), by omega⟩
      · have hd1_lt : vd1 i < vm n := by
          have h1 := (stepInv_all (i + 1) (by omega)).d1_lt_m (by omega)
          have hsub : i + 1 - 1 = i := by omega
          rw [hsub] at h1
          rcases Nat.eq_or_lt_of_le (by omega : i + 1 ≤ n) with heq | hlt'
          · rwa [heq] at h1
          · exact h1.trans (vm_lt_of_lt (by omega) hlt')
        exact ⟨(hi1.trans (n_le_vm i hi1)).trans hgt.le, by omega⟩
      · have h1 : 1 ≤ vd3 i := by
          have hinvi := stepInv_all i hi1
          have := hi1.trans (n_le_vm i hi1)
          have := hinvi.xy; have := hinvi.yz
          simp only [vd3, vm] at *; omega
        exact ⟨h1, by omega⟩
  have hMQ : Disjoint SM SQ := by
    rw [disjoint_left]
    intro d hdM hdQ
    rcases mem_image.mp hdM with ⟨j, hj, rfl⟩
    rcases mem_image.mp hdQ with ⟨i, hi, heq⟩
    exact vd1_gt_ne_vm (mem_Icc.mp (mem_filter.mp hi).1).1 (mem_Icc.mp hj).1
      (mem_filter.mp hi).2 heq
  have hM3 : Disjoint SM S3 := by
    rw [disjoint_left]
    intro d hdM hd3
    rcases mem_image.mp hdM with ⟨i, hi, rfl⟩
    rcases mem_image.mp hd3 with ⟨j, hj, heq⟩
    exact vm_ne_vd3 (mem_Icc.mp hi).1 (mem_Icc.mp (mem_filter.mp hj).1).1 heq.symm
  have hQ3 : Disjoint SQ S3 := by
    rw [disjoint_left]
    intro d hdQ hd3
    rcases mem_image.mp hdQ with ⟨i, hi, rfl⟩
    rcases mem_image.mp hd3 with ⟨j, hj, heq⟩
    exact vd1_gt_ne_vd3 (mem_Icc.mp (mem_filter.mp hi).1).1
      (mem_Icc.mp (mem_filter.mp hj).1).1 (mem_filter.mp hi).2 heq.symm
  have hcard : (Icc 1 (vm n - 1)).card = SM.card + SQ.card + S3.card := by
    rw [hEq, card_union_of_disjoint (disjoint_union_left.mpr ⟨hM3, hQ3⟩),
      card_union_of_disjoint hMQ]
  rw [Nat.card_Icc] at hcard
  have hSM : SM.card = n - 1 := by
    rw [card_image_of_injOn (fun a ha b hb hab => by
      rcases lt_trichotomy a b with h | rfl | h
      · exact absurd hab (vm_lt_of_lt (mem_Icc.mp ha).1 h).ne
      · rfl
      · exact absurd hab.symm (vm_lt_of_lt (mem_Icc.mp hb).1 h).ne), Nat.card_Icc]
    omega
  have hSQ : SQ.card = ((Icc 1 (n - 1)).filter fun i ↦ vm i < vd1 i).card :=
    card_image_of_injOn (fun a ha b hb hab =>
      vd1_gt_inj (mem_Icc.mp (mem_filter.mp ha).1).1 (mem_Icc.mp (mem_filter.mp hb).1).1
        (mem_filter.mp ha).2 (mem_filter.mp hb).2 hab)
  have hS3 : S3.card = ((Icc 1 (n - 1)).filter fun i ↦ vd3 i < vm n).card :=
    card_image_of_injOn (fun a ha b hb hab => by
      rcases lt_trichotomy a b with h | rfl | h
      · exact absurd hab (vd3_lt_of_lt (mem_Icc.mp (mem_filter.mp ha).1).1 h).ne
      · rfl
      · exact absurd hab.symm (vd3_lt_of_lt (mem_Icc.mp (mem_filter.mp hb).1).1 h).ne)
  -- Compare SQ.card with Q
  let Qprev := ((Icc 1 (n - 1)).filter fun i ↦ vm i < vd1 i)
  let Qcur := ((Icc 1 n).filter fun i ↦ vm i < vd1 i)
  have hQ_sub : Qprev ⊆ Qcur := by
    intro i hi
    simp only [mem_filter, mem_Icc, Qprev, Qcur] at hi ⊢
    exact ⟨⟨hi.1.1, by omega⟩, hi.2⟩
  have hQ_le : Qprev.card ≤ Q := card_le_card hQ_sub
  have hQ_ge : Q ≤ Qprev.card + 1 := by
    have hsub : Qcur ⊆ Qprev ∪ {n} := by
      intro i hi
      simp only [mem_filter, mem_Icc, mem_union, mem_singleton, Qprev, Qcur] at hi ⊢
      rcases Nat.eq_or_lt_of_le hi.1.2 with rfl | hlt
      · right; rfl
      · left; exact ⟨⟨hi.1.1, by omega⟩, hi.2⟩
    have := (card_le_card hsub).trans (card_union_le Qprev {n})
    simpa [Q, Qcur] using this
  -- Compare S3.card with B
  let A1 := (Icc 1 (n - 1)).filter fun i ↦ vd3 i < vm n
  let A2 := (Icc 1 (vm n)).filter fun i ↦ 2 * vm i ≤ vm n
  have hA_sub : A1 ⊆ A2 := by
    intro i hi
    simp only [mem_filter, mem_Icc, A1, A2] at hi ⊢
    have hinvi := stepInv_all i hi.1.1
    have h2m : 2 * vm i ≤ vd3 i := by
      have := hinvi.y_lo; have := hinvi.xy; have := hinvi.yz
      simp only [vd3, vm] at *; omega
    have hi_le : i ≤ vm n := (n_le_vm i hi.1.1).trans (by omega)
    exact ⟨⟨hi.1.1, hi_le⟩, by omega⟩
  have hB_ge : A1.card ≤ B := card_le_card hA_sub
  have hB_le : B ≤ A1.card + 2 := by
    -- Every i in A2 \ A1 has 2 * vm i <= vm n <= 2 * vm i + 2, so vm i in {vm n / 2 - 1, vm n / 2}
    have hdiff_le : (A2 \ A1).card ≤ 2 := by
      have himg : ((A2 \ A1).image vm) ⊆ {vm n / 2 - 1, vm n / 2} := by
        intro t ht
        rcases mem_image.mp ht with ⟨i, hi, rfl⟩
        rw [mem_sdiff] at hi
        obtain ⟨hA2, hnotA1⟩ := hi
        simp only [mem_filter, mem_Icc, A2] at hA2
        have hin_lt : i ≤ n - 1 := by
          have hmi_lt : vm i < vm n := by
            have : 1 ≤ vm i := hA2.1.1.trans (n_le_vm i hA2.1.1)
            omega
          by_contra hge
          push_neg at hge
          have hni : n ≤ i := by omega
          rcases Nat.eq_or_lt_of_le hni with rfl | hlt
          · omega
          · have := vm_lt_of_lt hn hlt; omega
        have hnot_lt : ¬ (vd3 i < vm n) := fun hlt =>
          hnotA1 (mem_filter.mpr ⟨mem_Icc.mpr ⟨hA2.1.1, hin_lt⟩, hlt⟩)
        have hinvi := stepInv_all i hA2.1.1
        have hd3_le : vd3 i ≤ 2 * vm i + 2 := by
          have := hinvi.y_hi; have := hinvi.xy; have := hinvi.yz
          simp only [vd3, vm] at *; omega
        simp only [mem_insert, mem_singleton]
        omega
      have hinj : ((A2 \ A1).image vm).card = (A2 \ A1).card :=
        card_image_of_injOn (fun a ha b hb hab => by
          have ha1 := (mem_Icc.mp (mem_filter.mp (mem_sdiff.mp ha).1).1).1
          have hb1 := (mem_Icc.mp (mem_filter.mp (mem_sdiff.mp hb).1).1).1
          rcases lt_trichotomy a b with h | rfl | h
          · exact absurd hab (vm_lt_of_lt ha1 h).ne
          · rfl
          · exact absurd hab.symm (vm_lt_of_lt hb1 h).ne)
      have hcard2 : ({vm n / 2 - 1, vm n / 2} : Finset ℕ).card ≤ 2 := by
        exact (card_insert_le _ _).trans (by simp)
      linarith [card_le_card himg]
    have hsplit := card_sdiff_add_card_eq_card hA_sub
    change (A2 \ A1).card + A1.card = B at hsplit
    omega
  have hmn1 : 1 ≤ vm n := hn.trans (n_le_vm n hn)
  have hmain : vm n = n + Qprev.card + A1.card := by
    change SQ.card = Qprev.card at hSQ
    change S3.card = A1.card at hS3
    rw [hSM, hSQ, hS3] at hcard
    omega
  omega

end OMA.Proof_arxiv_2412_08399_R1_H1

theorem OMA.solution : OMA.R_arxiv_2412_08399_R1.H1 := by
  refine ⟨OMA.Proof_arxiv_2412_08399_R1_H1.v, OMA.Proof_arxiv_2412_08399_R1_H1.v_isMex, ?_⟩
  dsimp only
  intro n hn
  have hinv := OMA.Proof_arxiv_2412_08399_R1_H1.stepInv_all n hn
  have hcb := OMA.Proof_arxiv_2412_08399_R1_H1.vm_counting_bounds n hn
  refine ⟨OMA.Proof_arxiv_2412_08399_R1_H1.n_le_vx n hn,
    OMA.Proof_arxiv_2412_08399_R1_H1.vx_le_three_mul n hn,
    OMA.Proof_arxiv_2412_08399_R1_H1.n_le_vm n hn,
    OMA.Proof_arxiv_2412_08399_R1_H1.vm_le_four_mul n hn,
    hinv.y_lo, hinv.y_hi, ?_, hcb.1, hcb.2,
    OMA.Proof_arxiv_2412_08399_R1_H1.vx_counting n hn⟩
  have := hinv.yz
  simp only [OMA.Proof_arxiv_2412_08399_R1_H1.vm, OMA.Proof_arxiv_2412_08399_R1_H1.vy,
    OMA.Proof_arxiv_2412_08399_R1_H1.vz] at this ⊢
  omega
