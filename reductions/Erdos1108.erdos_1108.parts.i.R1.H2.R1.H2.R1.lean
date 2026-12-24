import OMAReductions.R_Erdos1108_erdos_1108_parts_i_R1_H2_R1

/-!
For an even prime power that is a sum of distinct factorials, a prime `q` at
most the least selected index divides the root. The factorials at indices
`p * q` and above already vanish modulo `q ^ p`, so the shorter sum must be
divisible by `q ^ p`. When the least selected index is two, exact residue
calculations also constrain the membership of indices four through thirteen.
-/

namespace OMA.R_Erdos1108_erdos_1108_parts_i_R1_H2_R1_H2_R1

private theorem pow_dvd_multiple_factorial {q : ℕ} (hq : 0 < q) (e : ℕ) :
    q ^ e ∣ (e * q).factorial := by
  induction e with
  | zero => simp
  | succ e ih =>
      rw [pow_succ, Nat.succ_mul]
      exact (Nat.mul_dvd_mul ih (Nat.dvd_factorial hq le_rfl)).trans
        (Nat.factorial_mul_factorial_dvd_factorial_add (e * q) q)

private theorem tail_dvd {S : Finset ℕ} {d b : ℕ} (hd : d ∣ b.factorial) :
    d ∣ ∑ n ∈ S.filter (fun n => ¬ n < b), n.factorial := by
  apply Finset.dvd_sum
  intro n hn
  exact hd.trans (Nat.factorial_dvd_factorial (not_lt.mp (Finset.mem_filter.mp hn).2))

private theorem prefix_mod {S : Finset ℕ} {a d b : ℕ}
    (ha : a = ∑ n ∈ S, n.factorial) (hd : d ∣ b.factorial) :
    a % d = (∑ n ∈ S.filter (· < b), n.factorial) % d := by
  have hsplit :
      (∑ n ∈ S.filter (· < b), n.factorial) +
        (∑ n ∈ S.filter (fun n => ¬ n < b), n.factorial) = a := by
    rw [ha, Finset.sum_filter_add_sum_filter_not]
  calc
    a % d = ((∑ n ∈ S.filter (· < b), n.factorial) +
        (∑ n ∈ S.filter (fun n => ¬ n < b), n.factorial)) % d := by rw [hsplit]
    _ = _ := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (tail_dvd (S := S) hd),
      add_zero, Nat.mod_mod]

private theorem prime_prefix {S : Finset ℕ} {a p k : ℕ}
    (hmin : ∀ n ∈ S, k ≤ n) (ha : a = ∑ n ∈ S, n.factorial)
    (hm : ∃ m : ℕ, m ^ p = a) {q : ℕ} (hq : q.Prime) (hqk : q ≤ k) :
    q ^ p ∣ ∑ n ∈ S.filter (· < p * q), n.factorial := by
  have hqa : q ∣ a := by
    rw [ha]
    exact Finset.dvd_sum fun n hn => Nat.dvd_factorial hq.pos (hqk.trans (hmin n hn))
  obtain ⟨m, hm⟩ := hm
  have hqm : q ∣ m := hq.dvd_of_dvd_pow (hm ▸ hqa)
  have hqpa : q ^ p ∣ a := by
    rw [← hm]
    exact pow_dvd_pow_of_dvd hqm p
  apply Nat.dvd_of_mod_eq_zero
  rw [← prefix_mod ha (pow_dvd_multiple_factorial hq.pos p)]
  exact Nat.mod_eq_zero_of_dvd hqpa

private def middle (S : Finset ℕ) (b : ℕ) : Finset ℕ :=
  S.filter (fun n => 4 ≤ n ∧ n < b)

private theorem middle_subset (S : Finset ℕ) (b : ℕ) :
    middle S b ⊆ Finset.Icc 4 (b - 1) := by
  intro n hn
  obtain ⟨_, hfour, hlt⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_Icc.mpr ⟨hfour, by omega⟩

private theorem middle_mem {S : Finset ℕ} {b n : ℕ} (hfour : 4 ≤ n) (hlt : n < b) :
    n ∈ middle S b ↔ n ∈ S := by
  simp [middle, hfour, hlt]

private theorem prefix_two_three {S : Finset ℕ} (hmin : ∀ n ∈ S, 2 ≤ n)
    (h2 : 2 ∈ S) (h3 : 3 ∈ S) {b : ℕ} (hb : 4 ≤ b) :
    (∑ n ∈ S.filter (· < b), n.factorial) =
      8 + ∑ n ∈ middle S b, n.factorial := by
  have hlo : (S.filter (· < b)).filter (· < 4) = ({2, 3} : Finset ℕ) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hnS, _⟩, hn4⟩
      have h := hmin n hnS
      omega
    · rintro (rfl | rfl)
      · exact ⟨⟨h2, by omega⟩, by decide⟩
      · exact ⟨⟨h3, by omega⟩, by decide⟩
  have hhi : (S.filter (· < b)).filter (fun n => ¬ n < 4) = middle S b := by
    ext n
    simp only [middle, Finset.mem_filter, not_lt]
    tauto
  have hsplit :
      (∑ n ∈ (S.filter (· < b)).filter (· < 4), n.factorial) +
        (∑ n ∈ (S.filter (· < b)).filter (fun n => ¬ n < 4), n.factorial) =
          ∑ n ∈ S.filter (· < b), n.factorial := by
    rw [Finset.sum_filter_add_sum_filter_not]
  rw [← hsplit, hlo, hhi]
  norm_num [Finset.sum_insert, Nat.factorial_succ]

private theorem cube_mod_nine (m : ℕ) :
    m ^ 3 % 9 = 0 ∨ m ^ 3 % 9 = 1 ∨ m ^ 3 % 9 = 8 := by
  have hfinite : ∀ r : Fin 9,
      r.val ^ 3 % 9 = 0 ∨ r.val ^ 3 % 9 = 1 ∨ r.val ^ 3 % 9 = 8 := by decide
  have h := hfinite ⟨m % 9, Nat.mod_lt m (by decide)⟩
  change (m % 9) ^ 3 % 9 = 0 ∨ (m % 9) ^ 3 % 9 = 1 ∨ (m % 9) ^ 3 % 9 = 8 at h
  simpa only [← Nat.pow_mod] using h

private theorem cube_prefix_certificate :
    ∀ U ∈ (Finset.Icc 4 5 : Finset ℕ).powerset,
      ((8 + ∑ n ∈ U, n.factorial) % 9 = 0 ∨ (8 + ∑ n ∈ U, n.factorial) % 9 = 1 ∨
        (8 + ∑ n ∈ U, n.factorial) % 9 = 8) → (4 ∈ U ↔ 5 ∈ U) := by decide

private theorem fifth_prefix_certificate :
    ∀ U ∈ (Finset.Icc 4 7 : Finset ℕ).powerset,
      32 ∣ 8 + ∑ n ∈ U, n.factorial → (4 ∈ U ↔ 5 ∉ U) ∧ (6 ∈ U ↔ 7 ∈ U) := by decide

private theorem seventh_prefix_certificate :
    ∀ U ∈ (Finset.Icc 4 7 : Finset ℕ).powerset,
      128 ∣ 8 + ∑ n ∈ U, n.factorial → 5 ∈ U ∧ 4 ∉ U := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem eleventh_prefix_certificate :
    ∀ U ∈ (Finset.Icc 4 13 : Finset ℕ).powerset,
      2048 ∣ 8 + ∑ n ∈ U, n.factorial →
      U = ({5, 6, 7, 11, 12} : Finset ℕ) ∨ U = {5, 6, 7, 11, 13} := by decide

private theorem cubes_at_two {S : Finset ℕ} {a : ℕ} (hmin : ∀ n ∈ S, 2 ≤ n)
    (h2 : 2 ∈ S) (h3 : 3 ∈ S) (ha : a = ∑ n ∈ S, n.factorial)
    (hm : ∃ m : ℕ, m ^ 3 = a) : 4 ∈ S ↔ 5 ∈ S := by
  have hmod := prefix_mod ha (by decide : 9 ∣ (6 : ℕ).factorial)
  rw [prefix_two_three hmin h2 h3 (by decide : 4 ≤ 6)] at hmod
  obtain ⟨m, rfl⟩ := hm
  have h := cube_mod_nine m
  rw [hmod] at h
  have hc := cube_prefix_certificate _ (Finset.mem_powerset.mpr (middle_subset S 6)) h
  simpa only [middle_mem (by decide : 4 ≤ 4) (by decide : 4 < 6),
    middle_mem (by decide : 4 ≤ 5) (by decide : 5 < 6)] using hc

private theorem binary_prefix {S : Finset ℕ} {a p e b : ℕ} (hmin : ∀ n ∈ S, 2 ≤ n)
    (h2 : 2 ∈ S) (h3 : 3 ∈ S) (ha : a = ∑ n ∈ S, n.factorial) (hp : 2 ^ p ∣ a)
    (he : e ≤ p) (hb : 4 ≤ b) (hd : 2 ^ e ∣ b.factorial) :
    2 ^ e ∣ 8 + ∑ n ∈ middle S b, n.factorial := by
  have hmod := prefix_mod ha hd
  rw [prefix_two_three hmin h2 h3 hb] at hmod
  apply Nat.dvd_of_mod_eq_zero
  rw [← hmod]
  exact Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow 2 he).trans hp)

private def witness (p a k : ℕ) (S : Finset ℕ) : Prop :=
  k ∈ S ∧ (∀ n ∈ S, k ≤ n) ∧ 2 ≤ k ∧ (2 ∈ S ↔ 3 ∈ S) ∧
  a = ∑ n ∈ S, n.factorial ∧ (∃ m : ℕ, m ^ p = a) ∧ 2 ^ p ∣ a ∧
  (∃ q : ℕ, q.Prime ∧ q ≤ k ∧ k < 2 * q ∧
    q ^ 2 ∣ ∑ n ∈ S.filter (· < 2 * q), n.factorial ∧ ∃ n ∈ S, k < n ∧ n < 2 * q)

/-- Cubes with least selected index two. Indices four and five are selected together. -/
def H1 : Prop :=
  Set.Finite {a : ℕ | ∃ S : Finset ℕ, witness 3 a 2 S ∧ (4 ∈ S ↔ 5 ∈ S)}

/-- Higher prime powers with least selected index two and the forced small prefixes. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 3 ≤ p →
    Set.Finite {a : ℕ | ∃ S : Finset ℕ, 5 ≤ p ∧ witness p a 2 S ∧
      (4 ∈ S ↔ 5 ∉ S) ∧ (6 ∈ S ↔ 7 ∈ S) ∧ (7 ≤ p → 5 ∈ S ∧ 4 ∉ S) ∧
      (11 ≤ p → middle S 14 = ({5, 6, 7, 11, 12} : Finset ℕ) ∨
        middle S 14 = {5, 6, 7, 11, 13})}

/-- Least selected index at least four, with the full divisibility tests on short sums. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 3 ≤ p →
    Set.Finite {a : ℕ | ∃ (S : Finset ℕ) (k : ℕ), 4 ≤ k ∧ witness p a k S ∧
      ∀ q : ℕ, q.Prime → q ≤ k → q ^ p ∣ ∑ n ∈ S.filter (· < p * q), n.factorial}

theorem main : H1 → H2 → H3 → OMA.R_Erdos1108_erdos_1108_parts_i_R1_H2_R1.H2 := by
  intro hcube hhigher hlarge p hp hp3
  refine ((hcube.union (hhigher p hp hp3)).union (hlarge p hp hp3)).subset ?_
  rintro a ⟨S, k, hkS, hmin, hk2, h23, ha, hm, htwo, hgap⟩
  by_cases hk : k = 2
  · subst k
    have h3S := h23.mp hkS
    by_cases h3p : p = 3
    · subst p
      exact Or.inl (Or.inl ⟨S, ⟨hkS, hmin, hk2, h23, ha, hm, htwo, hgap⟩,
        cubes_at_two hmin hkS h3S ha hm⟩)
    · have hp5 : 5 ≤ p := by
        by_contra! hn
        have he : p = 4 := by omega
        subst p
        norm_num at hp
      have h32 : 32 ∣ 8 + ∑ n ∈ middle S 8, n.factorial :=
        binary_prefix hmin hkS h3S ha htwo hp5 (by decide) (by decide)
      have h32' := fifth_prefix_certificate _ (Finset.mem_powerset.mpr (middle_subset S 8)) h32
      have h4 : 4 ∈ S ↔ 5 ∉ S := by
        simpa only [middle_mem (by decide : 4 ≤ 4) (by decide : 4 < 8),
          middle_mem (by decide : 4 ≤ 5) (by decide : 5 < 8)] using h32'.1
      have h6 : 6 ∈ S ↔ 7 ∈ S := by
        simpa only [middle_mem (by decide : 4 ≤ 6) (by decide : 6 < 8),
          middle_mem (by decide : 4 ≤ 7) (by decide : 7 < 8)] using h32'.2
      refine Or.inl (Or.inr ⟨S, hp5, ⟨hkS, hmin, hk2, h23, ha, hm, htwo, hgap⟩,
        h4, h6, ?_, ?_⟩)
      · intro hp7
        have h128 : 128 ∣ 8 + ∑ n ∈ middle S 8, n.factorial :=
          binary_prefix hmin hkS h3S ha htwo hp7 (by decide) (by decide)
        have h := seventh_prefix_certificate _ (Finset.mem_powerset.mpr (middle_subset S 8)) h128
        simpa only [middle_mem (by decide : 4 ≤ 4) (by decide : 4 < 8),
          middle_mem (by decide : 4 ≤ 5) (by decide : 5 < 8)] using h
      · intro hp11
        have h2048 : 2048 ∣ 8 + ∑ n ∈ middle S 14, n.factorial :=
          binary_prefix hmin hkS h3S ha htwo hp11 (by decide) (by decide)
        exact eleventh_prefix_certificate _ (Finset.mem_powerset.mpr (middle_subset S 14)) h2048
  · have hk4 : 4 ≤ k := by
      by_contra! hn
      have he : k = 3 := by omega
      subst k
      have h2S := h23.mpr hkS
      have := hmin 2 h2S
      omega
    refine Or.inr ⟨S, k, hk4, ⟨hkS, hmin, hk2, h23, ha, hm, htwo, hgap⟩, ?_⟩
    intro q hq hqk
    exact prime_prefix hmin ha hm hq hqk

end OMA.R_Erdos1108_erdos_1108_parts_i_R1_H2_R1_H2_R1
