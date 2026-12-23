import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R2_H2_R1

-- Reduction Erdos1191.erdos_1191.parts.i.R2.H2.R1.H2.R1 of step Erdos1191.erdos_1191.parts.i.R2.H2.R1.H2
-- Credit: @Sovexe

namespace OMA.R_Erdos1191_erdos_1191_parts_i_R2_H2_R1_H2_R1

open Set

/-- Paired concentrations: the old prefix and the disjoint next four
dyadic blocks simultaneously have arbitrarily large normalized counts. -/
def H1 : Prop :=
  ∀ A : Set ℕ, A.Infinite → (∀ a ∈ A, 1 ≤ a) → IsSidon A →
    (∀ B : ℕ, ∃ k : ℕ,
      B * 2^k < (A ∩ Icc 1 (2^k)).ncard^2 * k ∧
      B * 2^k < (A ∩ Ioc (2^k) (2^(k+4))).ncard^2 * k) →
    ∀ d J : ℕ, 0 < d → ∃ j, J ≤ j ∧ d * (A ∩ Icc 1 (2^j)).ncard ^ 2 * j ≤ 2 ^ j

/-- Isolated bursts: on a family of scales the old prefix has uniformly
bounded profile but the new shell has unbounded profile. -/
def H2 : Prop :=
  ∀ A : Set ℕ, A.Infinite → (∀ a ∈ A, 1 ≤ a) → IsSidon A →
    (∃ D : ℕ, ∀ B : ℕ, ∃ k : ℕ,
      (A ∩ Icc 1 (2^k)).ncard^2 * k ≤ D * 2^k ∧
      B * 2^k < (A ∩ Ioc (2^k) (2^(k+4))).ncard^2 * k) →
    ∀ d J : ℕ, 0 < d → ∃ j, J ≤ j ∧ d * (A ∩ Icc 1 (2^j)).ncard ^ 2 * j ≤ 2 ^ j

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a32651bf1ad61234d057237d0c8eea0387ef901f/reductions/Erdos1191.erdos_1191.parts.i.R3.H2.R1.lean#L762-L775 (via LTS Wiki)
theorem prefix_add_shell (A : Set ℕ) (j : ℕ) :
    (A ∩ Icc 1 (2^j)).ncard + (A ∩ Ioc (2^j) (2^(j+4))).ncard = (A ∩ Icc 1 (2^(j+4))).ncard := by
  have hs : 2^j ≤ (2:ℕ)^(j+4) := Nat.pow_le_pow_right (by decide) (by omega)
  have hd : Disjoint (A ∩ Icc 1 (2^j)) (A ∩ Ioc (2^j) (2^(j+4))) := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact (not_lt_of_ge hx.2.2) hy.2.1
  have hu : (A ∩ Icc 1 (2^j)) ∪ (A ∩ Ioc (2^j) (2^(j+4))) = A ∩ Icc 1 (2^(j+4)) := by
    ext x
    simp only [mem_union,mem_inter_iff,mem_Icc,mem_Ioc]
    have : 0 < (2:ℕ)^j := by positivity
    grind
  exact ((ncard_union_eq hd ((finite_Icc _ _).subset inter_subset_right)
    ((finite_Ioc _ _).subset inter_subset_right)).symm.trans (congrArg Set.ncard hu))

/-- A first crossing at k+4 puts more than half the points in the shell.
The shell alone crosses the same threshold, even measured at scale k. -/
lemma crossing (x y k B : ℕ) (hk : 4 ≤ k)
    (prev : x^2 * k ≤ B * 2^k)
    (now : B * 2^(k+4) < (x+y)^2 * (k+4)) :
    x < y ∧ B * 2^k < y^2 * k := by
  rw [pow_add] at now
  have h := Nat.mul_le_mul_left ((x+y)^2) (show k+4 ≤ 2*k by omega)
  have aux : 8 * (B * 2^k) < (x+y)^2*k := by linarith only [now,h]
  have sq := Nat.mul_le_mul_right k (show (x+y)^2 ≤ 2*x^2 + 2*y^2 by
    rcases le_total x y with hxy | hyx
    · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hxy
      nlinarith
    · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hyx
      nlinarith)
  have hy : B * 2^k < y^2 * k := by linarith only [sq, aux, prev, Nat.zero_le (B * 2^k)]
  refine ⟨?_, hy⟩
  by_contra! hle
  exact hy.not_ge ((Nat.mul_le_mul_right k (Nat.pow_le_pow_left hle 2)).trans prev)

lemma shell_spikes (A : Set ℕ)
    (spikes : ∀ B : ℕ, ∃ j : ℕ, B * 2^j < (A ∩ Icc 1 (2^j)).ncard^2 * j) :
    ∀ B : ℕ, ∃ k : ℕ, B * 2^k < (A ∩ Ioc (2^k) (2^(k+4))).ncard^2 * k := by
  classical
  intro B
  let c := fun j : ℕ => (A ∩ Icc 1 (2^j)).ncard
  let D := B + ∑ i ∈ Finset.range 8, c i ^ 2 * i
  let j := Nat.find (spikes D)
  have now : D * 2^j < c j ^ 2 * j := Nat.find_spec (spikes D)
  have hj : 8 ≤ j := by
    by_contra! lt
    have le : c j ^ 2 * j ≤ ∑ i ∈ Finset.range 8, c i ^ 2 * i :=
      Finset.single_le_sum (f := fun i => c i ^ 2 * i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr lt)
    have := Nat.le_mul_of_pos_right D (Nat.two_pow_pos j)
    unfold D at *
    omega
  let k := j - 4
  have hkj : k+4 = j := by dsimp [k]; omega
  have prev : c k ^ 2 * k ≤ D * 2^k :=
    le_of_not_gt (Nat.find_min (spikes D) (show k < j by omega))
  change D * 2^j < (A ∩ Icc 1 (2^j)).ncard ^ 2 * j at now
  rw [← hkj, ← prefix_add_shell] at now
  exact ⟨k, lt_of_le_of_lt (Nat.mul_le_mul_right _ (show B ≤ D by unfold D; omega))
    (crossing _ _ k D (by omega) prev now).2⟩

theorem main : H1 → H2 → OMA.R_Erdos1191_erdos_1191_parts_i_R2_H2_R1.H2 := by
  intro paired isolated d hd
  refine ⟨0, ?_⟩
  intro J j₀ _ _ A hi hp hs _ _ spikes
  have bursts := shell_spikes A (fun B => by
    obtain ⟨j, _, h⟩ := spikes B
    exact ⟨j, h⟩)
  by_cases h : ∀ B : ℕ, ∃ k : ℕ,
      B * 2^k < (A ∩ Icc 1 (2^k)).ncard^2 * k ∧
      B * 2^k < (A ∩ Ioc (2^k) (2^(k+4))).ncard^2 * k
  · exact paired A hi hp hs h d J hd
  push Not at h
  obtain ⟨D, bound⟩ := h
  refine isolated A hi hp hs ?_ d J hd
  refine ⟨D, ?_⟩
  intro B
  obtain ⟨k, hk⟩ := bursts (max B D)
  refine ⟨k, ?_, lt_of_le_of_lt (Nat.mul_le_mul_right _ (le_max_left B D)) hk⟩
  by_contra! big
  exact hk.not_ge ((bound k big).trans (Nat.mul_le_mul_right _ (le_max_right B D)))

end OMA.R_Erdos1191_erdos_1191_parts_i_R2_H2_R1_H2_R1


