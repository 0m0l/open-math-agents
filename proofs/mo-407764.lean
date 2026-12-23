import OMAStatements.S_mo_407764

namespace OMA.S_mo_407764

section Proof

variable {L0 L1 L2 : Type}
  [AddCommGroup L0] [Module ℂ L0]
  [AddCommGroup L1] [Module ℂ L1]
  [AddCommGroup L2] [Module ℂ L2]

private noncomputable def psi (L : DGLA L0 L1 L2) (φ : ℕ → L1) (ξ : L0) : ℕ → ℕ → L1
  | n, 0 => φ n
  | 0, _ + 1 => 0
  | 1, 1 => L.d0 ξ
  | n + 1, k + 1 => (-(2 : ℂ) / ((k + 1 : ℕ) : ℂ)) • L.br01 ξ (psi L φ ξ n k)

private lemma psi_zero_left (L : DGLA L0 L1 L2) (φ : ℕ → L1) (h0 : φ 0 = 0) (ξ : L0) (k : ℕ) :
    psi L φ ξ 0 k = 0 := by
  cases k with
  | zero => exact h0
  | succ k => rfl

private lemma psi_gt (L : DGLA L0 L1 L2) (φ : ℕ → L1) (h0 : φ 0 = 0) (ξ : L0) :
    ∀ n k, n < k → psi L φ ξ n k = 0 := by
  intro n
  induction n with
  | zero =>
    intro k _
    exact psi_zero_left L φ h0 ξ k
  | succ n ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ m =>
      have hnm : n < m := by omega
      cases n with
      | zero =>
        cases m with
        | zero => omega
        | succ m' =>
          simp only [psi, map_zero, smul_zero]
      | succ n' =>
        simp only [psi, ih m hnm, map_zero, smul_zero]

private lemma psi_succ_smul (L : DGLA L0 L1 L2) (φ : ℕ → L1) (h0 : φ 0 = 0) (ξ : L0)
    (n k : ℕ) :
    ((k + 1 : ℕ) : ℂ) • psi L φ ξ (n + 1) (k + 1) =
    (if n = 0 ∧ k = 0 then L.d0 ξ else 0) + (-2 : ℂ) • L.br01 ξ (psi L φ ξ n k) := by
  by_cases h : n = 0 ∧ k = 0
  · rcases h with ⟨rfl, rfl⟩
    simp [psi, h0]
  · have hne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hpsi : psi L φ ξ (n + 1) (k + 1) =
        (-(2 : ℂ) / ((k + 1 : ℕ) : ℂ)) • L.br01 ξ (psi L φ ξ n k) := by
      cases n with
      | zero =>
        cases k with
        | zero => exact (h ⟨rfl, rfl⟩).elim
        | succ k' => rfl
      | succ n' => rfl
    rw [if_neg h, zero_add, hpsi, smul_smul]
    congr 1
    field_simp [hne]

private noncomputable def defect (L : DGLA L0 L1 L2) (φ : ℕ → L1) (ξ : L0) (n k : ℕ) : L2 :=
  L.d1 (psi L φ ξ n k) +
  ∑ i ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (k + 1),
    L.br11 (psi L φ ξ i a) (psi L φ ξ (n - i) (k - a))

private lemma sum_range_symm {M : Type} [AddCommMonoid M] (n k : ℕ) (f : ℕ → ℕ → ℕ → ℕ → M) :
    ∑ i ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (k + 1), f i (n - i) a (k - a) =
    ∑ i ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (k + 1), f (n - i) i (k - a) a := by
  rw [← Finset.sum_range_reflect (fun i => ∑ a ∈ Finset.range (k + 1), f (n - i) i (k - a) a) (n + 1)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : n + 1 - 1 - i = n - i := by omega
  have h2 : n - (n - i) = i := by omega
  simp only [h1, h2]
  rw [← Finset.sum_range_reflect (fun a => f i (n - i) (k - a) a) (k + 1)]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have h3 : k + 1 - 1 - a = k - a := by omega
  have h4 : k - (k - a) = a := by omega
  simp only [h3, h4]

private lemma defect_zero_right (L : DGLA L0 L1 L2) (φ : ℕ → L1) (hmc : IsMC L φ) (ξ : L0)
    (n : ℕ) : defect L φ ξ n 0 = 0 := by
  simp only [defect, Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, psi]
  exact hmc.2 n

private lemma defect_zero_left (L : DGLA L0 L1 L2) (φ : ℕ → L1) (h0 : φ 0 = 0) (ξ : L0)
    (k : ℕ) : defect L φ ξ 0 k = 0 := by
  simp [defect, psi_zero_left L φ h0 ξ]

private lemma defect_step (L : DGLA L0 L1 L2) (φ : ℕ → L1) (h0 : φ 0 = 0) (ξ : L0)
    (n k : ℕ) :
    ((k + 1 : ℕ) : ℂ) • defect L φ ξ (n + 1) (k + 1) =
    (-2 : ℂ) • L.br02 ξ (defect L φ ξ n k) := by
  dsimp only [defect]
  rw [smul_add, ← map_smul, psi_succ_smul L φ h0 ξ n k, map_add, map_smul, L.d1_br01]
  have hd0 : L.d1 (if n = 0 ∧ k = 0 then L.d0 ξ else 0) = 0 := by
    split_ifs
    · exact L.d1_d0 ξ
    · exact map_zero L.d1
  rw [hd0, zero_add]
  have hsum_split :
      ((k + 1 : ℕ) : ℂ) •
        ∑ i ∈ Finset.range (n + 2), ∑ a ∈ Finset.range (k + 2),
          L.br11 (psi L φ ξ i a) (psi L φ ξ (n + 1 - i) (k + 1 - a)) =
      (2 : ℂ) •
        ∑ i ∈ Finset.range (n + 2), ∑ a ∈ Finset.range (k + 2),
          (a : ℂ) • L.br11 (psi L φ ξ i a) (psi L φ ξ (n + 1 - i) (k + 1 - a)) := by
    rw [Finset.smul_sum]
    have h1 :
        ∑ i ∈ Finset.range (n + 2), ((k + 1 : ℕ) : ℂ) •
          ∑ a ∈ Finset.range (k + 2),
            L.br11 (psi L φ ξ i a) (psi L φ ξ (n + 1 - i) (k + 1 - a)) =
        (∑ i ∈ Finset.range (n + 2), ∑ a ∈ Finset.range (k + 2),
          (a : ℂ) • L.br11 (psi L φ ξ i a) (psi L φ ξ (n + 1 - i) (k + 1 - a))) +
        (∑ i ∈ Finset.range (n + 2), ∑ a ∈ Finset.range (k + 2),
          ((k + 1 - a : ℕ) : ℂ) •
            L.br11 (psi L φ ξ i a) (psi L φ ξ (n + 1 - i) (k + 1 - a))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha' : a ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [← add_smul]
      congr 1
      exact_mod_cast (Nat.add_sub_of_le ha').symm
    rw [h1]
    have h2 :
        ∑ i ∈ Finset.range (n + 2), ∑ a ∈ Finset.range (k + 2),
          ((k + 1 - a : ℕ) : ℂ) •
            L.br11 (psi L φ ξ i a) (psi L φ ξ (n + 1 - i) (k + 1 - a)) =
        ∑ i ∈ Finset.range (n + 2), ∑ a ∈ Finset.range (k + 2),
          (a : ℂ) • L.br11 (psi L φ ξ i a) (psi L φ ξ (n + 1 - i) (k + 1 - a)) := by
      rw [sum_range_symm (n + 1) (k + 1)
        (fun i j a b => (b : ℂ) • L.br11 (psi L φ ξ i a) (psi L φ ξ j b))]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
      rw [L.br11_symm]
    rw [h2, two_smul]
  rw [hsum_split]
  have hshift :
      ∑ i ∈ Finset.range (n + 2), ∑ a ∈ Finset.range (k + 2),
        (a : ℂ) • L.br11 (psi L φ ξ i a) (psi L φ ξ (n + 1 - i) (k + 1 - a)) =
      ∑ i ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (k + 1),
        L.br11 (((a + 1 : ℕ) : ℂ) • psi L φ ξ (i + 1) (a + 1))
               (psi L φ ξ (n - i) (k - a)) := by
    rw [Finset.sum_range_succ']
    have hzero_i :
        ∑ a ∈ Finset.range (k + 2),
          (a : ℂ) • L.br11 (psi L φ ξ 0 a) (psi L φ ξ (n + 1 - 0) (k + 1 - a)) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      simp [psi_zero_left L φ h0 ξ a]
    rw [hzero_i, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_smul, add_zero, Nat.succ_sub_succ_eq_sub, map_smul,
      LinearMap.smul_apply]
  rw [hshift]
  have hexpand :
      ∑ i ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (k + 1),
        L.br11 (((a + 1 : ℕ) : ℂ) • psi L φ ξ (i + 1) (a + 1))
               (psi L φ ξ (n - i) (k - a)) =
      L.br11 (L.d0 ξ) (psi L φ ξ n k) +
      (-2 : ℂ) • ∑ i ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (k + 1),
        L.br11 (L.br01 ξ (psi L φ ξ i a)) (psi L φ ξ (n - i) (k - a)) := by
    have hterm : ∀ i a,
        L.br11 (((a + 1 : ℕ) : ℂ) • psi L φ ξ (i + 1) (a + 1))
               (psi L φ ξ (n - i) (k - a)) =
        (if i = 0 ∧ a = 0 then L.br11 (L.d0 ξ) (psi L φ ξ n k) else 0) +
        (-2 : ℂ) • L.br11 (L.br01 ξ (psi L φ ξ i a)) (psi L φ ξ (n - i) (k - a)) := by
      intro i a
      rw [psi_succ_smul L φ h0 ξ i a, map_add, LinearMap.add_apply, map_smul,
        LinearMap.smul_apply]
      congr 1
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩
        simp
      · simp
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single 0]
      · rw [Finset.sum_eq_single 0]
        · simp
        · intro a _ ha; simp [ha]
        · intro h0'; exact (h0' (Finset.mem_range.mpr (Nat.succ_pos k))).elim
      · intro i _ hi
        refine Finset.sum_eq_zero fun a _ => ?_
        simp [hi]
      · intro h0'; exact (h0' (Finset.mem_range.mpr (Nat.succ_pos n))).elim
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.smul_sum]
  rw [hexpand]
  have hjacobi :
      L.br02 ξ (∑ i ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (k + 1),
        L.br11 (psi L φ ξ i a) (psi L φ ξ (n - i) (k - a))) =
      (2 : ℂ) • ∑ i ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (k + 1),
        L.br11 (L.br01 ξ (psi L φ ξ i a)) (psi L φ ξ (n - i) (k - a)) := by
    simp_rw [map_sum, L.jacobi011, Finset.sum_add_distrib]
    have hsym :
        ∑ i ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (k + 1),
          L.br11 (psi L φ ξ i a) (L.br01 ξ (psi L φ ξ (n - i) (k - a))) =
        ∑ i ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (k + 1),
          L.br11 (L.br01 ξ (psi L φ ξ i a)) (psi L φ ξ (n - i) (k - a)) := by
      rw [sum_range_symm n k
        (fun i j a b => L.br11 (psi L φ ξ i a) (L.br01 ξ (psi L φ ξ j b)))]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
      rw [L.br11_symm]
    rw [hsym, two_smul]
  rw [map_add, hjacobi]
  module

private lemma defect_eq_zero (L : DGLA L0 L1 L2) (φ : ℕ → L1) (hmc : IsMC L φ) (ξ : L0) :
    ∀ n k, defect L φ ξ n k = 0 := by
  intro n
  induction n with
  | zero =>
    intro k
    exact defect_zero_left L φ hmc.1 ξ k
  | succ n ih =>
    intro k
    cases k with
    | zero => exact defect_zero_right L φ hmc ξ (n + 1)
    | succ k =>
      have hstep := defect_step L φ hmc.1 ξ n k
      rw [ih k, map_zero, smul_zero] at hstep
      have hne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      exact (smul_eq_zero.mp hstep).resolve_left hne

end Proof

end OMA.S_mo_407764

theorem OMA.solution : type_of% @OMA.S_mo_407764.main := by
  intro L0 L1 L2 _ _ _ _ _ _ L φ hmc φ1' ⟨ξ, hφ1'⟩
  refine ⟨fun n => ∑ k ∈ Finset.range (n + 1), OMA.S_mo_407764.psi L φ ξ n k, ⟨?_, ?_⟩, ?_⟩
  · simp [OMA.S_mo_407764.psi, hmc.1]
  · intro n
    have hsum_zero :
        ∑ k ∈ Finset.range (n + 1), OMA.S_mo_407764.defect L φ ξ n k = 0 :=
      Finset.sum_eq_zero fun k _ => OMA.S_mo_407764.defect_eq_zero L φ hmc ξ n k
    rw [← hsum_zero]
    simp only [OMA.S_mo_407764.defect, Finset.sum_add_distrib, map_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [LinearMap.sum_apply]
    have hswap :
        ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (n - i + 1),
          L.br11 (OMA.S_mo_407764.psi L φ ξ i a) (OMA.S_mo_407764.psi L φ ξ (n - i) b) =
        ∑ k ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (k + 1),
          L.br11 (OMA.S_mo_407764.psi L φ ξ i a) (OMA.S_mo_407764.psi L φ ξ (n - i) (k - a)) := by
      have h1 :
          ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (n - i + 1),
            L.br11 (OMA.S_mo_407764.psi L φ ξ i a) (OMA.S_mo_407764.psi L φ ξ (n - i) b) =
          ∑ p ∈ (Finset.range (i + 1)) ×ˢ (Finset.range (n - i + 1)),
            L.br11 (OMA.S_mo_407764.psi L φ ξ i p.1) (OMA.S_mo_407764.psi L φ ξ (n - i) p.2) :=
        (Finset.sum_product (Finset.range (i + 1)) (Finset.range (n - i + 1))
          (fun p => L.br11 (OMA.S_mo_407764.psi L φ ξ i p.1)
                           (OMA.S_mo_407764.psi L φ ξ (n - i) p.2))).symm
      rw [h1]
      have h2 :
          ∑ k ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (k + 1),
            L.br11 (OMA.S_mo_407764.psi L φ ξ i a) (OMA.S_mo_407764.psi L φ ξ (n - i) (k - a)) =
          ∑ p ∈ (Finset.range (n + 1)).sigma (fun k => Finset.range (k + 1)),
            L.br11 (OMA.S_mo_407764.psi L φ ξ i p.2)
                   (OMA.S_mo_407764.psi L φ ξ (n - i) (p.1 - p.2)) :=
        (Finset.sum_sigma (Finset.range (n + 1)) (fun k => Finset.range (k + 1))
          (fun p => L.br11 (OMA.S_mo_407764.psi L φ ξ i p.2)
                           (OMA.S_mo_407764.psi L φ ξ (n - i) (p.1 - p.2)))).symm
      rw [h2]
      refine Finset.sum_bij_ne_zero (fun p _ _ => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro p hp _
        simp only [Finset.mem_product, Finset.mem_range] at hp
        simp only [Finset.mem_sigma, Finset.mem_range]
        omega
      · intro p1 _ _ p2 _ _ h
        have h1 := congrArg Sigma.fst h
        have h2 := congrArg Sigma.snd h
        dsimp only at h1 h2
        ext <;> omega
      · intro q hq hne
        simp only [Finset.mem_sigma, Finset.mem_range] at hq
        have h1 : q.2 ≤ i := by
          by_contra hlt
          push Not at hlt
          apply hne
          simp [OMA.S_mo_407764.psi_gt L φ hmc.1 ξ i q.2 hlt]
        have h2 : q.1 - q.2 ≤ n - i := by
          by_contra hlt
          push Not at hlt
          apply hne
          simp [OMA.S_mo_407764.psi_gt L φ hmc.1 ξ (n - i) (q.1 - q.2) hlt]
        refine ⟨(q.2, q.1 - q.2), ?_, ?_, ?_⟩
        · simp only [Finset.mem_product, Finset.mem_range]
          omega
        · exact hne
        · cases q with
          | mk q1 q2 =>
            dsimp only at hq
            exact Sigma.ext (by dsimp only; omega) HEq.rfl
      · intro p _ _
        simp only [Nat.add_sub_cancel_left]
    rw [Finset.sum_comm]
    exact hswap
  · simp [Finset.sum_range_succ, OMA.S_mo_407764.psi, hφ1']
