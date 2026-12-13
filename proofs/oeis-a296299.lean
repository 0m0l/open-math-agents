import OMAStatements.S_oeis_a296299

/-!
For pivot level `j`, the coefficient monomials use subsets of the indices below `j - 1`.
The two adjoint actions preserve this family, and every basis vector above degree one
has a predecessor under one of the actions. Evaluation on individual variables proves
linear independence.

The weighted subset counts for these monomials give finite lists of dimensions. Their
recursion alternates between concatenation and joining two lists at a common endpoint.
Dekking's substitution carries each pair of successive lists to the next pair.
-/

namespace OMA.P_oeis_a296299

open OMA.S_oeis_a296299
open Finset

private abbrev K := ZMod 2
private abbrev E := Module.End K Lambda

private noncomputable def mono (S : Finset ℕ) : Lambda := Finsupp.single S 1

private lemma mono_def (S : Finset ℕ) : mono S = Finsupp.single S 1 := rfl

private noncomputable def mulMono (S : Finset ℕ) : E :=
  Finsupp.linearCombination K fun T => if Disjoint S T then mono (S ∪ T) else 0

private noncomputable def mulOp : Lambda →ₗ[K] E :=
  Finsupp.linearCombination K mulMono

private noncomputable def delVar (i : ℕ) : E :=
  Finsupp.linearCombination K fun S => if i ∈ S then mono (S.erase i) else 0

private lemma end_ext {f g : E} (h : ∀ S, f (mono S) = g (mono S)) : f = g := by
  apply Finsupp.lhom_ext'
  intro S
  apply LinearMap.ext_ring
  exact h S

@[simp] private lemma mulMono_mono (S T : Finset ℕ) :
    mulMono S (mono T) = if Disjoint S T then mono (S ∪ T) else 0 := by
  simp [mulMono, mono]

@[simp] private lemma mulOp_mono (S : Finset ℕ) : mulOp (mono S) = mulMono S := by
  simp [mulOp, mono]

@[simp] private lemma partial_mono (i : ℕ) (S : Finset ℕ) :
    delVar i (mono S) = if i ∈ S then mono (S.erase i) else 0 := by
  simp [delVar, mono]

@[simp] private lemma pivot_mono (i : ℕ) (S : Finset ℕ) :
    pivot i (mono S) = pivotOnBasis i S := by
  simp [pivot, mono]

private lemma mulMono_mul (S T : Finset ℕ) :
    mulMono S * mulMono T = if Disjoint S T then mulMono (S ∪ T) else 0 := by
  apply end_ext
  intro U
  simp only [Module.End.mul_apply, mulMono_mono]
  by_cases hST : Disjoint S T <;> by_cases hTU : Disjoint T U <;>
    by_cases hSU : Disjoint S U <;>
    simp [hST, hTU, hSU, disjoint_union_left, disjoint_union_right, union_assoc]

private lemma mulMono_comm (S T : Finset ℕ) : mulMono S * mulMono T = mulMono T * mulMono S := by
  simp only [mulMono_mul]
  by_cases h : Disjoint S T
  · simp [h, h.symm, union_comm S T]
  · have h' : ¬ Disjoint T S := fun h' => h h'.symm
    simp [h, h']

@[simp] private lemma mulMono_empty : mulMono ∅ = 1 := by
  apply end_ext
  simp

private lemma single_eq_smul_mono (T : Finset ℕ) (c : K) :
    Finsupp.single T c = c • mono T := by
  simp [mono, Finsupp.smul_single]

private lemma mulOp_mulMono (S : Finset ℕ) (u : Lambda) :
    mulOp (mulMono S u) = mulMono S * mulOp u := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy, mul_add]
  | single T c =>
    rw [single_eq_smul_mono]
    simp [mulMono_mul]
    split <;> simp

private lemma mulOp_comm (u : Lambda) (S : Finset ℕ) :
    mulOp u * mulMono S = mulMono S * mulOp u := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [add_mul, mul_add, hx, hy]
  | single T c =>
    rw [single_eq_smul_mono]
    simp [mulMono_comm T S]

private lemma mulOp_on_unit (u : Lambda) : mulOp u (mono ∅) = u := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single T c =>
    rw [single_eq_smul_mono]
    simp

private noncomputable abbrev comm (f g : E) : E := lieBracket f g

private lemma comm_def (f g : E) : comm f g = f * g - g * f := rfl

private lemma comm_symm (f g : E) : comm f g = comm g f := by
  ext u S
  simp [comm_def, sub_eq_add_neg, ZMod.neg_eq_self_mod_two, add_comm]

private lemma comm_eq_zero {f g : E} (h : f * g = g * f) : comm f g = 0 := by
  apply LinearMap.ext
  intro u
  simp only [comm_def, LinearMap.sub_apply, LinearMap.zero_apply, sub_eq_zero]
  exact LinearMap.congr_fun h u

private lemma comm_add_left (f g h : E) : comm (f + g) h = comm f h + comm g h := by
  apply LinearMap.ext
  intro u
  simp only [comm_def, LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply, map_add]
  abel

private lemma comm_add_right (f g h : E) : comm f (g + h) = comm f g + comm f h := by
  apply LinearMap.ext
  intro u
  simp only [comm_def, LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply, map_add]
  abel

private lemma comm_mul_left (f g h : E) :
    comm (f * g) h = f * comm g h + comm f h * g := by
  apply LinearMap.ext
  intro u
  simp only [comm_def, LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply, map_sub]
  abel

private lemma comm_mul_right (f g h : E) :
    comm f (g * h) = comm f g * h + g * comm f h := by
  apply LinearMap.ext
  intro u
  simp only [comm_def, LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply, map_sub]
  abel

private lemma comm_comm (f g h : E) :
    comm (comm f g) h = comm f (comm g h) - comm g (comm f h) := by
  apply LinearMap.ext
  intro u
  simp only [comm_def, LinearMap.sub_apply, Module.End.mul_apply, map_sub]
  abel

private lemma partial_mulMono (i : ℕ) (S : Finset ℕ) :
    comm (delVar i) (mulMono S) = mulOp (delVar i (mono S)) := by
  apply end_ext
  intro T
  simp only [comm_def, LinearMap.sub_apply, Module.End.mul_apply, partial_mono, mulMono_mono]
  by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T
  · have hn : ¬ Disjoint S T := fun h => (disjoint_left.mp h hiS) hiT
    have hd : Disjoint S (T.erase i) ↔ Disjoint (S.erase i) T := by
      simp only [disjoint_left, mem_erase]
      aesop
    have hu : S ∪ T.erase i = S.erase i ∪ T := by
      ext k
      by_cases hk : k = i <;> simp_all
    simp only [hiS, hiT, if_true, hn, if_false, map_zero, zero_sub, mulOp_mono, mulMono_mono,
      hd, hu]
    split <;> simp [mono, ZMod.neg_eq_self_mod_two, Finsupp.ext_iff]
  · have hd : Disjoint (S.erase i) T ↔ Disjoint S T := by
      simp only [disjoint_left, mem_erase]
      aesop
    have hu : (S ∪ T).erase i = S.erase i ∪ T := by
      ext k
      by_cases hk : k = i <;> simp_all
    simp [hiS, hiT, hd]
    split <;> simp [hiS, hu]
  · have hd : Disjoint S (T.erase i) ↔ Disjoint S T := by
      simp only [disjoint_left, mem_erase]
      aesop
    have hu : (S ∪ T).erase i = S ∪ T.erase i := by
      ext k
      by_cases hk : k = i <;> simp_all
    simp [hiS, hiT, hd]
    split <;> simp [hiT, hu]
  · by_cases hd : Disjoint S T <;> simp [hiS, hiT, hd]

private lemma pivotOnBasis_zero_of_lt {i : ℕ} {S : Finset ℕ} (h : ∀ k ∈ S, k < i) :
    pivotOnBasis i S = 0 := by
  unfold pivotOnBasis
  apply sum_eq_zero
  intro k hk
  simp [show ¬ i ≤ k by have := h k hk; omega]

private lemma pivotOnBasis_first {i k : ℕ} {S : Finset ℕ} (hik : i ≤ k) (hk : k ∈ S)
    (hd : Disjoint (Ico i k) S) :
    pivotOnBasis i S = if (k - i) % 2 = 0 then mono (Ico i k ∪ S.erase k) else 0 := by
  unfold pivotOnBasis
  rw [sum_eq_single k]
  · simp [hik, hd, mono]
  · intro l hl hne
    have hbad : ¬ (i ≤ l ∧ (l - i) % 2 = 0 ∧ Disjoint (Ico i l) S) := by
      rintro ⟨hil, _, hd'⟩
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact disjoint_left.mp hd (mem_Ico.mpr ⟨hil, hlt⟩) hl
      · exact disjoint_left.mp hd' (mem_Ico.mpr ⟨hik, hlt⟩) hk
    simp [hbad]
  · exact fun h => (h hk).elim

private lemma pivot_rec (i : ℕ) :
    pivot i = delVar i + mulMono (Ico i (i + 2)) * pivot (i + 2) := by
  apply end_ext
  intro S
  simp only [LinearMap.add_apply, Module.End.mul_apply, pivot_mono, partial_mono,
    pivotOnBasis, map_sum]
  have hsingle : (if i ∈ S then mono (S.erase i) else 0) =
      ∑ k ∈ S, if k = i then mono (S.erase i) else 0 := by
    by_cases hi : i ∈ S
    · rw [if_pos hi, sum_eq_single_of_mem i hi]
      · simp
      · intro k _ hki
        simp [hki]
    · rw [if_neg hi]
      symm
      exact sum_eq_zero fun k hk => if_neg (by rintro rfl; exact hi hk)
  rw [hsingle, ← sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  by_cases hki : k = i
  · subst k
    simp [mono]
  have hsmall : k < i + 2 → ¬ (i ≤ k ∧ (k - i) % 2 = 0 ∧ Disjoint (Ico i k) S) := by
    omega
  by_cases hik : i + 2 ≤ k
  · have hu : Ico i (i + 2) ∪ Ico (i + 2) k = Ico i k :=
      Ico_union_Ico_eq_Ico (by omega) hik
    have hd : Disjoint (Ico i (i + 2)) (S.erase k) ↔ Disjoint (Ico i (i + 2)) S := by
      simp only [disjoint_left, mem_erase, mem_Ico]
      aesop (add safe (by omega))
    have hpar : (k - i) % 2 = (k - (i + 2)) % 2 := by omega
    have hi : i ≤ k := by omega
    simp only [hki, if_false, zero_add, hi, hik, true_and, hpar, ← hu,
      disjoint_union_left]
    by_cases hpar' : (k - (i + 2)) % 2 = 0 <;>
      by_cases hdis : Disjoint (Ico (i + 2) k) S <;>
      simp [hpar', hdis, ← mono_def, mulMono_mono, disjoint_union_right,
        Ico_disjoint_Ico_consecutive, hd, union_assoc]
  · simp [hik, hki, hsmall (by omega)]

private def IsDer (d : E) : Prop :=
  ∀ u : Lambda, comm d (mulOp u) = mulOp (d u)

private lemma deriv_of_mono {d : E}
    (h : ∀ S, comm d (mulMono S) = mulOp (d (mono S))) : IsDer d := by
  intro u
  induction u using Finsupp.induction_linear with
  | zero =>
    rw [map_zero, map_zero]
    exact comm_eq_zero (by simp)
  | add x y hx hy => simp [comm_add_right, hx, hy]
  | single S c =>
    rw [single_eq_smul_mono]
    simp only [map_smul, mulOp_mono, comm_def, mul_smul_comm, smul_mul_assoc]
    apply LinearMap.ext
    intro u
    have hu := LinearMap.congr_fun (h S) u
    simp only [comm_def, LinearMap.sub_apply] at hu
    simpa only [LinearMap.sub_apply, LinearMap.smul_apply, smul_sub] using congrArg (c • ·) hu

private lemma partial_deriv (i : ℕ) : IsDer (delVar i) :=
  deriv_of_mono (partial_mulMono i)

private lemma pivot_deriv_bounded (d i : ℕ) (S T : Finset ℕ)
    (hS : ∀ k ∈ S, k < i + d) (hT : ∀ k ∈ T, k < i + d) :
    comm (pivot i) (mulMono S) (mono T) = mulOp (pivot i (mono S)) (mono T) := by
  induction d generalizing i with
  | zero =>
    have hs : pivot i (mono S) = 0 := by
      rw [pivot_mono, pivotOnBasis_zero_of_lt]
      simpa using hS
    have ht : pivot i (mono T) = 0 := by
      rw [pivot_mono, pivotOnBasis_zero_of_lt]
      simpa using hT
    have hu : pivot i (mono (S ∪ T)) = 0 := by
      rw [pivot_mono, pivotOnBasis_zero_of_lt]
      intro k hk
      rcases mem_union.mp hk with hk | hk
      · simpa using hS k hk
      · simpa using hT k hk
    simp only [comm_def, LinearMap.sub_apply, Module.End.mul_apply, hs, ht, mulMono_mono,
      map_zero, LinearMap.zero_apply, sub_zero]
    split <;> simp [hu]
  | succ d ih =>
    have hr := ih (i + 2) (fun k hk => by have := hS k hk; omega)
      (fun k hk => by have := hT k hk; omega)
    rw [pivot_rec i, comm_add_left, partial_mulMono, comm_mul_left]
    rw [show comm (mulMono (Ico i (i + 2))) (mulMono S) = 0 by
      exact comm_eq_zero (mulMono_comm _ _)]
    simp only [zero_mul, add_zero, LinearMap.add_apply, Module.End.mul_apply, hr,
      map_add, mulOp_mulMono]

private lemma pivot_deriv (i : ℕ) : IsDer (pivot i) := by
  apply deriv_of_mono
  intro S
  apply end_ext
  intro T
  let d := (S ∪ T).sup id + 1
  apply pivot_deriv_bounded d i S T
  · intro k hk
    have h : k ≤ (S ∪ T).sup id := le_sup (f := id) (mem_union_left T hk)
    omega
  · intro k hk
    have h : k ≤ (S ∪ T).sup id := le_sup (f := id) (mem_union_right S hk)
    omega

private lemma deriv_comm {d e : E} (hd : IsDer d) (he : IsDer e) : IsDer (comm d e) := by
  intro u
  rw [comm_comm, he, hd, hd, he]
  simp [comm_def, Module.End.mul_apply]

private lemma deriv_zero : IsDer (0 : E) := by
  intro u
  rw [LinearMap.zero_apply, map_zero]
  exact comm_eq_zero (by simp)

private lemma deriv_unit {d : E} (hd : IsDer d) : d (mono ∅) = 0 := by
  have h := hd (mono ∅)
  rw [mulOp_mono, mulMono_empty, comm_eq_zero (by simp)] at h
  simpa [mulOp_on_unit] using congrArg (fun f : E => f (mono ∅)) h.symm

private lemma deriv_leibniz {d : E} (hd : IsDer d) (u v : Lambda) :
    d (mulOp u v) = mulOp (d u) v + mulOp u (d v) := by
  have h := congrArg (fun f : E => f v) (hd u)
  simp only [comm_def, LinearMap.sub_apply, Module.End.mul_apply] at h
  exact sub_eq_iff_eq_add.mp h

private lemma deriv_ext {d e : E} (hd : IsDer d) (he : IsDer e)
    (h : ∀ k, d (mono {k}) = e (mono {k})) : d = e := by
  apply end_ext
  intro S
  induction S using Finset.induction_on with
  | empty => rw [deriv_unit hd, deriv_unit he]
  | @insert k S hk ih =>
    have hm : mulOp (mono {k}) (mono S) = mono (insert k S) := by simp [hk]
    rw [← hm, deriv_leibniz hd, deriv_leibniz he, h, ih]

private lemma pivot_singleton (i k : ℕ) : pivot i (mono {k}) =
    if i ≤ k ∧ (k - i) % 2 = 0 then mono (Ico i k) else 0 := by
  simp only [pivot_mono, pivotOnBasis, sum_singleton, erase_singleton, union_empty]
  have hd : Disjoint (Ico i k) ({k} : Finset ℕ) := by
    simp [disjoint_singleton_right, mem_Ico]
  simp [hd, mono]

private lemma partial_pivot {i j : ℕ} (hij : i < j) : comm (delVar i) (pivot j) = 0 := by
  apply deriv_ext (deriv_comm (partial_deriv i) (pivot_deriv j)) deriv_zero
  intro k
  have hi : i ∉ Ico j k := by simp [mem_Ico, show ¬ j ≤ i by omega]
  have hp : pivot j (mono ∅) = 0 := deriv_unit (pivot_deriv j)
  simp only [comm_def, LinearMap.sub_apply, Module.End.mul_apply,
    pivot_singleton, partial_mono, LinearMap.zero_apply]
  by_cases hki : i = k
  · subst k
    simp [show ¬ j ≤ i by omega, hp]
  · by_cases hk : j ≤ k ∧ (k - j) % 2 = 0 <;> simp [hki, hk, hi]

private lemma pivot_mulMono (i : ℕ) (S : Finset ℕ) :
    comm (pivot i) (mulMono S) = mulOp (pivot i (mono S)) := by
  simpa using pivot_deriv i (mono S)

private lemma ico_two (i : ℕ) : Ico i (i + 2) = {i, i + 1} := by
  ext k
  simp [mem_Ico]
  omega

private lemma pivot_on_pair (i : ℕ) :
    pivot (i + 1) (mono (Ico i (i + 2))) = mono {i} := by
  rw [pivot_mono, pivotOnBasis_first (k := i + 1) le_rfl]
  · simp only [Nat.sub_self, Nat.zero_mod, if_true, Ico_self, empty_union]
    congr 1
    ext k
    simp [ico_two]
    omega
  · simp [ico_two]
  · simp

private lemma pivot_adjacent (i : ℕ) :
    comm (pivot i) (pivot (i + 1)) = mulMono {i} * pivot (i + 2) := by
  let A := Ico i (i + 2)
  rw [pivot_rec i, comm_add_left, partial_pivot (by omega), zero_add, comm_mul_left,
    comm_symm (mulMono A), pivot_mulMono, pivot_on_pair, mulOp_mono]
  suffices h : mulMono A * comm (pivot (i + 2)) (pivot (i + 1)) = 0 by rw [h, zero_add]
  have h₁ : mulMono A * mulMono (Ico (i + 1) (i + 1 + 2)) = 0 := by
    rw [mulMono_mul, if_neg]
    exact fun h => (disjoint_left.mp h) (a := i + 1) (by simp [A, mem_Ico]) (by simp [mem_Ico])
  have h₂ : mulMono A * mulMono {i + 1} = 0 := by
    rw [mulMono_mul, if_neg]
    exact fun h => disjoint_left.mp h (by simp [A, mem_Ico]) (mem_singleton_self _)
  rw [comm_symm (pivot (i + 2)), pivot_rec (i + 1), comm_add_left, partial_pivot (by omega),
    zero_add, comm_mul_left, comm_symm (mulMono (Ico (i + 1) (i + 1 + 2))),
    pivot_mulMono, pivot_on_pair, mulOp_mono, mul_add, ← mul_assoc, h₁, zero_mul,
    ← mul_assoc, h₂, zero_mul, add_zero]

private lemma pivot_comm_of_le (i d : ℕ) :
    comm (pivot i) (pivot (i + d)) =
      if d % 2 = 0 then 0 else mulMono (Ico i (i + d)) * pivot (i + d + 1) := by
  induction d using Nat.twoStepInduction generalizing i with
  | zero => simpa using (comm_eq_zero (f := pivot i) (g := pivot i) rfl)
  | one => simpa [Nat.Ico_succ_singleton] using pivot_adjacent i
  | more d ih _ =>
    have hpos : i + 2 ≤ i + (d + 2) := by omega
    have hz : pivot (i + (d + 2)) (mono (Ico i (i + 2))) = 0 := by
      rw [pivot_mono, pivotOnBasis_zero_of_lt]
      intro k hk
      have := (mem_Ico.mp hk).2
      omega
    have he : i + 2 + d = i + (d + 2) := by omega
    have hp : (d + 2) % 2 = d % 2 := by omega
    rw [pivot_rec i, comm_add_left, partial_pivot (by omega), zero_add, comm_mul_left,
      comm_symm (mulMono _), pivot_mulMono, hz, map_zero, zero_mul, add_zero, ← he, ih, hp]
    split
    · simp
    · rw [← mul_assoc, mulMono_mul, if_pos (Ico_disjoint_Ico_consecutive _ _ _),
        Ico_union_Ico_eq_Ico (by omega) (by omega)]

private lemma pivot_comm {i j : ℕ} (h : i ≤ j) :
    comm (pivot i) (pivot j) =
      if (j - i) % 2 = 0 then 0 else mulMono (Ico i j) * pivot (j + 1) := by
  simpa [Nat.add_sub_of_le h] using pivot_comm_of_le i (j - i)

/-! Each pivot contributes one basis vector per subset of the indices below its predecessor. -/

private def eps (m : ℕ) : ℕ := if m % 2 = 0 then 1 else 0

private def total : ℕ → ℕ
  | 0 => 0
  | m + 1 => 2 * total m + eps m

private def wt (m : ℕ) : ℕ := total m + eps m

private lemma total_step (m : ℕ) : total (m + 1) = total m + wt m := by
  simp [total, wt]
  omega

private lemma total_range (m : ℕ) : Finset.sum (range m) wt = total m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sum_range_succ, ih, total_step]

private lemma eps_pair (m : ℕ) : eps m + eps (m + 1) = 1 := by
  unfold eps
  split <;> split <;> omega

private lemma wt_step (m : ℕ) : wt (m + 1) = 2 * total m + 1 := by
  have := eps_pair m
  unfold wt
  rw [total]
  omega

private lemma wt_pos (m : ℕ) : 0 < wt m := by
  cases m with
  | zero => decide
  | succ m => rw [wt_step]; omega

private lemma total_ge (m : ℕ) : m ≤ total m := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    rw [total_step]
    have := wt_pos m
    omega

private lemma total_mono : Monotone total :=
  monotone_nat_of_le_succ fun m => by rw [total_step]; omega

private lemma sum_interval {i k : ℕ} (h : i ≤ k) :
    total i + Finset.sum (Ico i k) wt = total k := by
  rw [← total_range i, ← total_range k, ← sum_union]
  · have hu := Ico_union_Ico_eq_Ico (a := 0) (b := i) (c := k) (Nat.zero_le _) h
    simpa [Nat.Ico_zero_eq_range] using congrArg (fun S : Finset ℕ => Finset.sum S wt) hu
  · rw [← Nat.Ico_zero_eq_range]
    exact Ico_disjoint_Ico_consecutive _ _ _

private lemma wt_interval {i k : ℕ} (h : i ≤ k) (hp : (k - i) % 2 = 0) :
    wt i + Finset.sum (Ico i k) wt = wt k := by
  have he : eps k = eps i := by
    have : k % 2 = i % 2 := by omega
    simp [eps, this]
  have hs := sum_interval h
  change total i + eps i + (Ico i k).sum wt = total k + eps k
  omega

private lemma wt_interval_odd {i j : ℕ} (hi : i ≤ 1) (h : i ≤ j) (hp : (j - i) % 2 ≠ 0) :
    wt j + Finset.sum (Ico i j) wt + 1 = wt (j + 1) := by
  have hs := sum_interval h
  have he : eps j = total i := by
    interval_cases i <;> simp [eps, total] <;> omega
  rw [wt_step]
  change total j + eps j + (Ico i j).sum wt + 1 = 2 * total j + 1
  omega

private lemma wt_low {i : ℕ} (hi : i ≤ 1) : wt i = 1 := by
  interval_cases i <;> decide

private noncomputable def act (j : ℕ) (S : Finset ℕ) : E := mulMono S * pivot j

@[simp] private lemma act_empty (j : ℕ) : act j ∅ = pivot j := by simp [act]

private lemma act_first {i j k : ℕ} {S : Finset ℕ} (hik : i ≤ k) (hkj : k < j)
    (hk : k ∈ S) (hd : Disjoint (Ico i k) S) :
    comm (pivot i) (act j S) =
      if (k - i) % 2 = 0 then act j (Ico i k ∪ S.erase k) else 0 := by
  have hn : ¬ Disjoint S (Ico i j) :=
    fun h => disjoint_left.mp h hk (mem_Ico.mpr ⟨hik, hkj⟩)
  unfold act
  rw [comm_mul_right, pivot_mulMono, pivot_mono, pivotOnBasis_first hik hk hd,
    pivot_comm (by omega)]
  have hz : mulMono S * (if (j - i) % 2 = 0 then 0 else mulMono (Ico i j) * pivot (j + 1)) =
      0 := by
    split <;> simp [← mul_assoc, mulMono_mul, hn]
  rw [hz, add_zero]
  split <;> simp

private lemma act_none {i j : ℕ} {S : Finset ℕ} (hij : i ≤ j) (hS : ∀ k ∈ S, k < i) :
    comm (pivot i) (act j S) =
      if (j - i) % 2 = 0 then 0 else act (j + 1) (S ∪ Ico i j) := by
  have hd : Disjoint S (Ico i j) := by
    refine disjoint_left.mpr fun k hk hk' => ?_
    have := hS k hk
    have := (mem_Ico.mp hk').1
    omega
  unfold act
  rw [comm_mul_right, pivot_mulMono, pivot_mono, pivotOnBasis_zero_of_lt hS,
    map_zero, zero_mul, zero_add, pivot_comm hij]
  split <;> simp [← mul_assoc, mulMono_mul, hd]

private structure Index where
  level : ℕ
  coeff : Finset ℕ
  bounded : coeff ⊆ range (level - 1)

private noncomputable def vec (p : Index) : E := act p.level p.coeff

private def Grade (n : ℕ) (p : Index) : Prop := n + Finset.sum p.coeff wt = wt p.level

private lemma index_lower {p : Index} {n : ℕ} (hp : Grade n p) (hj : 0 < p.level) :
    total (p.level - 1) + 1 ≤ n := by
  have hm : Finset.sum p.coeff wt ≤ Finset.sum (range (p.level - 1)) wt :=
    sum_le_sum_of_subset p.bounded
  rw [total_range] at hm
  have hw : wt p.level = 2 * total (p.level - 1) + 1 := by
    conv_lhs => rw [show p.level = (p.level - 1) + 1 by omega]
    exact wt_step _
  unfold Grade at hp
  omega

private lemma index_level_le {p : Index} {n : ℕ} (hp : Grade n p) : p.level ≤ n := by
  obtain hj | hj := Nat.eq_zero_or_pos p.level
  · simp [hj]
  · have := index_lower hp hj
    have := total_ge (p.level - 1)
    omega

private lemma grade_zero_impossible {p : Index} (h : Grade 0 p) : False := by
  have hj : p.level = 0 := Nat.le_zero.mp (index_level_le h)
  have hc : p.coeff = ∅ := by simpa [hj] using p.bounded
  simp [Grade, hj, hc, wt, eps, total] at h

private lemma index_upper {p : Index} {n : ℕ} (hp : Grade n p) : n ≤ wt p.level := by
  unfold Grade at hp
  omega

private lemma act_closed {i n : ℕ} (hi : i ≤ 1) {p : Index} (hp : Grade n p) :
    comm (pivot i) (vec p) = 0 ∨
      ∃ q : Index, Grade (n + 1) q ∧ comm (pivot i) (vec p) = vec q := by
  rcases p with ⟨j, S, hS⟩
  change n + Finset.sum S wt = wt j at hp
  change comm (pivot i) (act j S) = 0 ∨ _
  by_cases hij : i ≤ j
  · classical
    by_cases h : (S.filter fun k => i ≤ k).Nonempty
    · obtain ⟨k, hk, hkmin⟩ := exists_min_image _ id h
      obtain ⟨hkS, hik⟩ := mem_filter.mp hk
      have hkj : k < j - 1 := mem_range.mp (hS hkS)
      have hd : Disjoint (Ico i k) S := by
        refine disjoint_left.mpr fun l hl hlS => ?_
        obtain ⟨hil, hlk⟩ := mem_Ico.mp hl
        have hkl : k ≤ l := hkmin l (mem_filter.mpr ⟨hlS, hil⟩)
        omega
      rw [act_first hik (by omega) hkS hd]
      by_cases hp' : (k - i) % 2 = 0
      · right
        have hq : Ico i k ∪ S.erase k ⊆ range (j - 1) := by
          refine union_subset ?_ ((erase_subset _ _).trans hS)
          intro l hl
          have := (mem_Ico.mp hl).2
          exact mem_range.mpr (by omega)
        refine ⟨⟨j, _, hq⟩, ?_, (act_first (j := j) hik (by omega) hkS hd).trans (if_pos hp')⟩
        have ha := wt_interval hik hp'
        have hb : (S.erase k).sum wt + wt k = S.sum wt := sum_erase_add S wt hkS
        have hc : Disjoint (Ico i k) (S.erase k) := hd.mono_right (erase_subset _ _)
        change n + 1 + Finset.sum (Ico i k ∪ S.erase k) wt = wt j
        have hs : (Ico i k ∪ S.erase k).sum wt = (Ico i k).sum wt + (S.erase k).sum wt :=
          sum_union hc
        rw [hs]
        have := wt_low hi
        omega
      · exact Or.inl (if_neg hp')
    · have hsmall : ∀ k ∈ S, k < i := by
        intro k hk
        by_contra! hki
        exact h ⟨k, mem_filter.mpr ⟨hk, hki⟩⟩
      rw [act_none hij hsmall]
      by_cases hp' : (j - i) % 2 = 0
      · exact Or.inl (if_pos hp')
      · right
        have hq : S ∪ Ico i j ⊆ range (j + 1 - 1) := by
          simp only [Nat.add_sub_cancel]
          exact union_subset
            (hS.trans (range_mono (Nat.sub_le _ _)))
            (fun k hk => mem_range.mpr (mem_Ico.mp hk).2)
        refine ⟨⟨j + 1, _, hq⟩, ?_, (act_none hij hsmall).trans (if_neg hp')⟩
        have hd : Disjoint S (Ico i j) := disjoint_left.mpr fun k hk hk' => by
          have := hsmall k hk
          have := (mem_Ico.mp hk').1
          omega
        change n + 1 + Finset.sum (S ∪ Ico i j) wt = wt (j + 1)
        have hs : (S ∪ Ico i j).sum wt = S.sum wt + (Ico i j).sum wt := sum_union hd
        rw [hs]
        have := wt_interval_odd hi hij hp'
        omega
  · have hj : j = 0 := by omega
    have hi' : i = 1 := by omega
    subst j
    subst i
    have hS' : S = ∅ := by simpa using hS
    subst S
    have hn : n = 1 := by simpa [wt, eps, total] using hp
    subst n
    right
    refine ⟨⟨2, {0}, by decide⟩, (by change 2 + Finset.sum {0} wt = wt 2; decide), ?_⟩
    change comm (pivot 1) (act 0 ∅) = act 2 {0}
    rw [act_empty, comm_symm, pivot_adjacent]
    rfl

private lemma act_predecessor {p : Index} {n : ℕ} (hp : Grade (n + 2) p) :
    ∃ i ≤ 1, ∃ q : Index, Grade (n + 1) q ∧ comm (pivot i) (vec q) = vec p := by
  classical
  have hj : 2 ≤ p.level := by
    by_contra! h
    have hu := index_upper hp
    rw [wt_low (by omega : p.level ≤ 1)] at hu
    omega
  rcases p with ⟨j, S, hS⟩
  change 2 ≤ j at hj
  change n + 2 + Finset.sum S wt = wt j at hp
  by_cases hfull : S = range (j - 1)
  · obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hS hfull
    subst S
    let i := if l % 2 = 0 then 1 else 0
    have hi : i ≤ 1 := by unfold i; split <;> omega
    have hil : i ≤ l - 1 := by unfold i; split <;> omega
    have hil' : i ≤ l := by omega
    have hpar : (l - i) % 2 ≠ 0 := by unfold i; split <;> omega
    have hq : range i ⊆ range (l - 1) := range_mono hil
    refine ⟨i, hi, ⟨l, range i, hq⟩, ?_, ?_⟩
    · have h₁ := wt_interval_odd hi hil' hpar
      have h₂ := sum_interval hil'
      rw [total_range] at hp
      change n + 1 + Finset.sum (range i) wt = wt l
      rw [total_range]
      omega
    · change comm (pivot i) (act l (range i)) = act (l + 1) (range l)
      rw [act_none hil' (fun k hk => mem_range.mp hk), if_neg hpar]
      congr 1
      simpa [Nat.Ico_zero_eq_range] using
        (Ico_union_Ico_eq_Ico (Nat.zero_le i) hil')
  · have hne : (range (j - 1) \ S).Nonempty := by
      by_contra! h
      exact hfull (subset_antisymm hS (sdiff_eq_empty_iff_subset.mp h))
    obtain ⟨k, hk, hmin⟩ := exists_min_image _ id hne
    obtain ⟨hkr, hkS⟩ := mem_sdiff.mp hk
    have hkj := mem_range.mp hkr
    let i := k % 2
    have hi : i ≤ 1 := by dsimp [i]; omega
    have hik : i ≤ k := by dsimp [i]; omega
    have hpar : (k - i) % 2 = 0 := by dsimp [i]; omega
    let A := Ico i k
    have hA : A ⊆ S := by
      intro t ht
      have htk := (mem_Ico.mp ht).2
      by_contra! htS
      have hkt : k ≤ t :=
        hmin t (mem_sdiff.mpr ⟨mem_range.mpr (by omega), htS⟩)
      omega
    let U := insert k (S \ A)
    have hU : U ⊆ range (j - 1) :=
      insert_subset_iff.mpr ⟨hkr, (sdiff_subset : S \ A ⊆ S).trans hS⟩
    have hk' : k ∉ S \ A := fun h => hkS (mem_sdiff.mp h).1
    have hErase : U.erase k = S \ A := erase_insert hk'
    have hDisj : Disjoint A U := by
      refine disjoint_left.mpr fun t ht htU => ?_
      rcases mem_insert.mp htU with rfl | ht'
      · exact (Nat.lt_irrefl _) (mem_Ico.mp ht).2
      · exact (mem_sdiff.mp ht').2 ht
    have hUnion : A ∪ U.erase k = S := by
      rw [hErase, union_comm, sdiff_union_of_subset hA]
    refine ⟨i, hi, ⟨j, U, hU⟩, ?_, ?_⟩
    · change n + 1 + Finset.sum U wt = wt j
      have hu : Finset.sum U wt = wt k + Finset.sum (S \ A) wt := sum_insert hk'
      have hs : Finset.sum (S \ A) wt + Finset.sum A wt = Finset.sum S wt := sum_sdiff hA
      have hw : wt i + Finset.sum A wt = wt k := wt_interval hik hpar
      have hi' := wt_low hi
      omega
    · change comm (pivot i) (act j U) = act j S
      rw [act_first hik (by omega) (mem_insert_self _ _) hDisj, if_pos hpar, hUnion]

private noncomputable def gradedSpan (n : ℕ) : Submodule K E :=
  Submodule.span K (Set.range fun p : {p : Index // Grade n p} => vec p.val)

private lemma vec_mem_gradedSpan {p : Index} {n : ℕ} (h : Grade n p) :
    vec p ∈ gradedSpan n :=
  Submodule.subset_span ⟨⟨p, h⟩, rfl⟩

private noncomputable def adjoint (x : E) : E →ₗ[K] E where
  toFun := comm x
  map_add' := comm_add_right x
  map_smul' c y := by
    apply LinearMap.ext
    intro u
    simp only [comm_def, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
      map_smul, smul_sub, RingHom.id_apply]

private lemma Rcomp_eq_span (n : ℕ) : Rcomp n = gradedSpan n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [Rcomp, gradedSpan]
    apply le_antisymm bot_le
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨p, hp⟩, rfl⟩
    exact (grade_zero_impossible hp).elim
  | one =>
    rw [Rcomp, gradedSpan]
    congr 1
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨⟨⟨0, ∅, by simp⟩, by change 1 + Finset.sum ∅ wt = wt 0; decide⟩, act_empty 0⟩
      · exact ⟨⟨⟨1, ∅, by simp⟩, by change 1 + Finset.sum ∅ wt = wt 1; decide⟩, act_empty 1⟩
    · rintro ⟨⟨p, hp⟩, rfl⟩
      have hj := index_level_le hp
      have he : p.coeff = ∅ := by
        have hn : p.level - 1 = 0 := by omega
        simpa [hn] using p.bounded
      have h : p.level = 0 ∨ p.level = 1 := by omega
      rcases h with h | h <;> simp [vec, he, h]
  | more n _ ih =>
    rw [Rcomp, ih]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨x, hx, y, hy, rfl⟩
      have h : ∃ i ≤ 1, x = pivot i := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · exact ⟨0, by decide, rfl⟩
        · exact ⟨1, by decide, rfl⟩
      obtain ⟨i, hi, rfl⟩ := h
      change adjoint (pivot i) y ∈ gradedSpan (n + 2)
      have hm : (gradedSpan (n + 1)).map (adjoint (pivot i)) ≤ gradedSpan (n + 2) := by
        rw [gradedSpan, Submodule.map_span]
        apply Submodule.span_le.mpr
        rintro _ ⟨_, ⟨⟨p, hp⟩, rfl⟩, rfl⟩
        obtain hzero | ⟨q, hq, he⟩ := act_closed hi hp
        · change comm (pivot i) (vec p) ∈ gradedSpan (n + 2)
          rw [hzero]
          exact Submodule.zero_mem _
        · change comm (pivot i) (vec p) ∈ gradedSpan (n + 2)
          rw [he]
          exact vec_mem_gradedSpan hq
      exact hm (Submodule.mem_map_of_mem hy)
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨p, hp⟩, rfl⟩
      obtain ⟨i, hi, q, hq, he⟩ := act_predecessor hp
      apply Submodule.subset_span
      refine ⟨pivot i, ?_, vec q, vec_mem_gradedSpan hq, he.symm⟩
      have h : i = 0 ∨ i = 1 := by omega
      rcases h with rfl | rfl <;> simp

private lemma vec_on_level (p : Index) : vec p (mono {p.level}) = mono p.coeff := by
  rw [vec, act, Module.End.mul_apply, pivot_singleton]
  simp

private lemma vec_on_lt (p : Index) {k : ℕ} (hk : k < p.level) :
    vec p (mono {k}) = 0 := by
  rw [vec, act, Module.End.mul_apply, pivot_singleton]
  simp [show ¬ p.level ≤ k by omega]

private lemma vec_independent : LinearIndependent K vec := by
  classical
  refine (linearIndependent_iff (R := K) (v := vec)).mpr ?_
  intro f hf
  by_contra! hn
  have hs : f.support.Nonempty := by simpa [Finsupp.support_eq_empty] using hn
  obtain ⟨p, hp, hmin⟩ := exists_min_image f.support Index.level hs
  have h := congrArg (fun e : E => e (mono {p.level}) p.coeff) hf
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply,
    Finsupp.finsetSum_apply, LinearMap.smul_apply, Finsupp.smul_apply, LinearMap.zero_apply,
    Finsupp.zero_apply] at h
  rw [sum_eq_single p] at h
  · rw [vec_on_level] at h
    have h' : f p = 0 := by simpa [mono] using h
    exact (Finsupp.mem_support_iff.mp hp) h'
  · intro q hq hne
    have hle := hmin q hq
    obtain he | hlt := eq_or_lt_of_le hle
    · have hc : p.coeff ≠ q.coeff := by
        intro hc
        apply hne
        cases p
        cases q
        simp_all
      have hq' := vec_on_level q
      rw [← he] at hq'
      rw [hq']
      simp [mono, hc.symm]
    · rw [vec_on_lt q hlt]
      simp
  · exact fun h => (h hp).elim

/-! Complementing the coefficient subset lists each pivot's degrees in increasing weight order. -/

private def layer (m n : ℕ) : Finset (Finset ℕ) :=
  (range m).powerset.filter fun S => n = total m + 1 + Finset.sum S wt

private lemma layer_mem {m n : ℕ} {S : Finset ℕ} :
    S ∈ layer m n ↔ S ⊆ range m ∧ n = total m + 1 + Finset.sum S wt := by
  simp [layer]

private lemma mass_compl {m : ℕ} {S : Finset ℕ} (h : S ⊆ range m) :
    Finset.sum (range m \ S) wt + Finset.sum S wt = total m := by
  rw [← total_range]
  exact sum_sdiff h

private def layerIndex {m n : ℕ} (s : ↥(layer m n)) : {p : Index // Grade n p} := by
  have hs := layer_mem.mp s.property
  refine ⟨⟨m + 1, range m \ s.val, by simp only [Nat.add_sub_cancel]; exact sdiff_subset⟩, ?_⟩
  change n + Finset.sum (range m \ s.val) wt = wt (m + 1)
  have := mass_compl hs.1
  rw [wt_step]
  omega

private lemma compl_invol {m : ℕ} {S : Finset ℕ} (h : S ⊆ range m) :
    range m \ (range m \ S) = S := by
  ext k
  have := @h k
  simp_all

private lemma layerIndex_inj (m n : ℕ) :
    Function.Injective (layerIndex (m := m) (n := n)) := by
  intro s t h
  have he := congrArg (fun p : {p : Index // Grade n p} => range m \ p.val.coeff) h
  dsimp [layerIndex] at he
  rw [compl_invol (layer_mem.mp s.property).1, compl_invol (layer_mem.mp t.property).1] at he
  exact Subtype.ext he

private lemma layerIndex_surj_at {m n : ℕ} (p : {p : Index // Grade n p})
    (hl : p.val.level = m + 1) : ∃ s : ↥(layer m n), layerIndex s = p := by
  rcases p with ⟨⟨j, S, hS⟩, hp⟩
  change j = m + 1 at hl
  subst j
  have hs : S ⊆ range m := by simpa using hS
  have hg : n + Finset.sum S wt = 2 * total m + 1 := by
    simpa [Grade, wt_step] using hp
  have hc := mass_compl hs
  have hm : range m \ S ∈ layer m n :=
    layer_mem.mpr ⟨sdiff_subset, by omega⟩
  refine ⟨⟨_, hm⟩, Subtype.ext ?_⟩
  simp [layerIndex, compl_invol hs]

private lemma a_two_layers (m n : ℕ)
    (h : ∀ p : Index, Grade n p → p.level = m + 1 ∨ p.level = m + 2) :
    a n = (layer m n).card + (layer (m + 1) n).card := by
  classical
  let e : (↥(layer m n) ⊕ ↥(layer (m + 1) n)) ≃ {p : Index // Grade n p} :=
    Equiv.ofBijective (Sum.elim layerIndex layerIndex) (by
      constructor
      · intro s t hst
        cases s with
        | inl s =>
          cases t with
          | inl t => exact congrArg Sum.inl (layerIndex_inj m n hst)
          | inr t =>
            have he := congrArg (fun p : {p : Index // Grade n p} => p.val.level) hst
            change m + 1 = m + 1 + 1 at he
            omega
        | inr s =>
          cases t with
          | inl t =>
            have he := congrArg (fun p : {p : Index // Grade n p} => p.val.level) hst
            change m + 1 + 1 = m + 1 at he
            omega
          | inr t => exact congrArg Sum.inr (layerIndex_inj (m + 1) n hst)
      · intro p
        obtain h₁ | h₂ := h p.val p.property
        · obtain ⟨s, hs⟩ := layerIndex_surj_at p h₁
          exact ⟨Sum.inl s, hs⟩
        · obtain ⟨s, hs⟩ := layerIndex_surj_at (m := m + 1) p h₂
          exact ⟨Sum.inr s, hs⟩)
  let _ : Fintype {p : Index // Grade n p} := Fintype.ofEquiv _ e
  have hi : LinearIndependent K (fun p : {p : Index // Grade n p} => vec p.val) :=
    vec_independent.comp _ Subtype.val_injective
  rw [a, Rcomp_eq_span, gradedSpan, finrank_span_eq_card hi, ← Fintype.card_congr e,
    Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]

private def countSet (m t : ℕ) : Finset (Finset ℕ) :=
  (range m).powerset.filter fun S => Finset.sum S wt = t

private def countAt (m t : ℕ) : ℕ := (countSet m t).card

private lemma count_mem {m t : ℕ} {S : Finset ℕ} :
    S ∈ countSet m t ↔ S ⊆ range m ∧ Finset.sum S wt = t := by simp [countSet]

private lemma layer_card (m n : ℕ) :
    (layer m n).card =
      if total m + 1 ≤ n then countAt m (n - (total m + 1)) else 0 := by
  by_cases hn : total m + 1 ≤ n
  · rw [if_pos hn, countAt]
    congr 1
    ext S
    simp only [layer_mem, count_mem]
    constructor <;> intro h <;> exact ⟨h.1, by have := h.2; omega⟩
  · rw [if_neg hn, card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro S h
    have := (layer_mem.mp h).2
    omega

private lemma count_outside {m t : ℕ} (h : total m < t) : countAt m t = 0 := by
  rw [countAt, card_eq_zero]
  apply eq_empty_iff_forall_notMem.mpr
  intro S hs
  have hm : Finset.sum S wt ≤ Finset.sum (range m) wt := sum_le_sum_of_subset (count_mem.mp hs).1
  rw [total_range, (count_mem.mp hs).2] at hm
  omega

private lemma mass_zero {S : Finset ℕ} (h : Finset.sum S wt = 0) : S = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro k hk
  have h₁ : (S.erase k).sum wt + wt k = S.sum wt := sum_erase_add S wt hk
  rw [h] at h₁
  have h₂ := wt_pos k
  omega

private lemma count_zero (m : ℕ) : countAt m 0 = 1 := by
  have h : countSet m 0 = {∅} := by
    ext S
    simp only [count_mem, mem_singleton]
    exact ⟨fun h => mass_zero h.2, by rintro rfl; simp⟩
  simp [countAt, h]

private lemma count_total (m : ℕ) : countAt m (total m) = 1 := by
  have h : countSet m (total m) = {range m} := by
    ext S
    simp only [count_mem, mem_singleton]
    constructor
    · rintro ⟨hs, he⟩
      have hh := mass_compl hs
      exact subset_antisymm hs (sdiff_eq_empty_iff_subset.mp (mass_zero (by omega)))
    · rintro rfl
      simp [total_range]
  simp [countAt, h]

private lemma count_step (m t : ℕ) :
    countAt (m + 1) t = countAt m t + if wt m ≤ t then countAt m (t - wt m) else 0 := by
  let A := countSet m t
  let B := (range m).powerset.filter fun S => Finset.sum S wt + wt m = t
  have hmB : ∀ S ∈ B, m ∉ S := by
    intro S hs hm
    have hsub := mem_powerset.mp (mem_filter.mp hs).1
    exact (Nat.lt_irrefl m) (mem_range.mp (hsub hm))
  have hset : countSet (m + 1) t = A ∪ B.image (insert m) := by
    ext S
    simp only [mem_union, mem_image, count_mem, A, B, mem_filter, mem_powerset]
    constructor
    · rintro ⟨hs, he⟩
      by_cases hm : m ∈ S
      · right
        refine ⟨S.erase m, ⟨?_, sum_erase_add _ _ hm |>.trans he⟩, insert_erase hm⟩
        intro k hk
        obtain ⟨hne, hkS⟩ := mem_erase.mp hk
        have := mem_range.mp (hs hkS)
        exact mem_range.mpr (by omega)
      · left
        refine ⟨?_, he⟩
        intro k hk
        have hne : k ≠ m := fun e => hm (e ▸ hk)
        have := mem_range.mp (hs hk)
        exact mem_range.mpr (by omega)
    · rintro (⟨hs, he⟩ | ⟨U, ⟨hU, he⟩, rfl⟩)
      · exact ⟨hs.trans (range_mono (Nat.le_succ m)), he⟩
      · have hm := hmB U (mem_filter.mpr ⟨mem_powerset.mpr hU, he⟩)
        rw [sum_insert hm]
        exact ⟨by rw [range_add_one]; exact insert_subset_insert _ hU, (Nat.add_comm _ _).trans he⟩
  have hd : Disjoint A (B.image (insert m)) := by
    refine disjoint_left.mpr fun S hS hS' => ?_
    obtain ⟨U, _, rfl⟩ := mem_image.mp hS'
    have hsub := (count_mem.mp hS).1
    exact (Nat.lt_irrefl m) (mem_range.mp (hsub (mem_insert_self _ _)))
  have hi : Set.InjOn (fun S : Finset ℕ => insert m S) (B : Set (Finset ℕ)) := by
    intro S hS U hU h
    simpa [erase_insert (hmB S hS), erase_insert (hmB U hU)] using congrArg (erase · m) h
  have hB : B.card = if wt m ≤ t then countAt m (t - wt m) else 0 := by
    by_cases hw : wt m ≤ t
    · rw [if_pos hw, countAt]
      congr 1
      ext S
      simp only [B, mem_filter, mem_powerset, count_mem]
      constructor <;> intro h <;> exact ⟨h.1, by have := h.2; omega⟩
    · rw [if_neg hw, card_eq_zero]
      apply eq_empty_iff_forall_notMem.mpr
      intro S h
      have := (mem_filter.mp h).2
      omega
  rw [countAt, hset, card_union_of_disjoint hd, card_image_of_injOn hi, hB]
  rfl

/-! Each profile is the list of coefficients of the subset-weight generating polynomial. -/

private def profile (m : ℕ) : List ℕ :=
  (List.range (total m + 1)).map (countAt m)

@[simp] private lemma profile_length (m : ℕ) : (profile m).length = total m + 1 := by
  simp [profile]

private lemma profile_get (m x : ℕ) (h : x < (profile m).length) :
    (profile m)[x] = countAt m x := by
  simp [profile]

private lemma profile_ne_nil (m : ℕ) : profile m ≠ [] := by
  intro h
  have := profile_length m
  rw [h, List.length_nil] at this
  omega

private lemma profile_head (m : ℕ) : profile m = 1 :: (profile m).drop 1 := by
  have h := profile_get m 0 (by simp)
  cases hp : profile m with
  | nil => exact (profile_ne_nil m hp).elim
  | cons x L =>
    simp only [hp, List.getElem_cons_zero, count_zero] at h
    simp [h]

private lemma profile_last (m : ℕ) : (profile m).dropLast ++ [1] = profile m := by
  have h := List.dropLast_append_getLast (profile_ne_nil m)
  rw [List.getLast_eq_getElem, profile_get, profile_length, Nat.add_sub_cancel, count_total] at h
  exact h

private def glue (L R : List ℕ) : List ℕ :=
  L.dropLast ++ (2 :: R.drop 1)

private lemma glue_len {L R : List ℕ} (hR : R ≠ []) :
    (glue L R).length = L.length - 1 + R.length := by
  have := List.length_pos_iff.mpr hR
  simp only [glue, List.length_append, List.length_dropLast, List.length_cons, List.length_drop]
  omega

private lemma glue_left {L R : List ℕ} {x : ℕ} (hx : x < L.length - 1)
    (hg : x < (glue L R).length) : (glue L R)[x] = L[x]'(by omega) := by
  have h : x < L.dropLast.length := by simpa using hx
  unfold glue at hg ⊢
  rw [List.getElem_append_left h, List.getElem_dropLast]

private lemma glue_middle (L R : List ℕ) (hg : L.length - 1 < (glue L R).length) :
    (glue L R)[L.length - 1] = 2 := by
  have h : L.dropLast.length ≤ L.length - 1 := by simp
  unfold glue at hg ⊢
  rw [List.getElem_append_right h]
  simp

private lemma glue_right {L R : List ℕ} {x : ℕ} (hx : L.length - 1 < x)
    (hg : x < (glue L R).length) (hr : x - (L.length - 1) < R.length) :
    (glue L R)[x] = R[x - (L.length - 1)] := by
  have h : L.dropLast.length ≤ x := by simpa using hx.le
  unfold glue at hg ⊢
  rw [List.getElem_append_right h, List.getElem_cons]
  simp only [List.length_dropLast]
  rw [dif_neg (by omega), List.getElem_drop]
  congr 1
  omega

private lemma profile_even (m : ℕ) (hm : m % 2 = 0) :
    profile (m + 1) = profile m ++ profile m := by
  have hw : wt m = total m + 1 := by simp [wt, eps, hm]
  have ht : total (m + 1) = 2 * total m + 1 := by simp [total, eps, hm]
  apply List.ext_getElem
  · simp [ht]
    omega
  · intro x hx hy
    by_cases h : x < total m + 1
    · rw [List.getElem_append_left (by simpa using h), profile_get, profile_get, count_step,
        if_neg (by omega)]
      omega
    · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt h), profile_get, profile_get,
        profile_length, count_step, if_pos (by omega), count_outside (by omega : total m < x),
        zero_add, hw]

private lemma profile_odd (m : ℕ) (hm : m % 2 ≠ 0) :
    profile (m + 1) = glue (profile m) (profile m) := by
  have hw : wt m = total m := by simp [wt, eps, hm]
  have ht : total (m + 1) = 2 * total m := by simp [total, eps, hm]
  apply List.ext_getElem
  · rw [glue_len (profile_ne_nil m)]
    simp [ht]
    omega
  · intro x hx hy
    have hlen : (profile m).length - 1 = total m := by simp
    rw [profile_get, count_step]
    rcases lt_trichotomy x (total m) with h | rfl | h
    · rw [glue_left (by omega) hy, profile_get, if_neg (by omega)]
      omega
    · have hmid := glue_middle (profile m) (profile m) (by omega)
      have hmid' : (glue (profile m) (profile m))[total m] = 2 := by
        simpa only [hlen] using hmid
      rw [hmid']
      simp [hw, count_total, count_zero]
    · have hlt : x < total (m + 1) + 1 := by simpa using hx
      rw [glue_right (by omega) hy (by simp; omega), profile_get, hlen, if_pos (by omega),
        count_outside h, zero_add, hw]

private def substitute (L : List ℕ) : List ℕ := L.flatMap mu

private lemma substitute_glue {L R : List ℕ}
    (hL : L.dropLast ++ [1] = L) (hR : R = 1 :: R.drop 1) :
    substitute (glue L R) = glue (substitute L) (substitute R) := by
  have h (A B : List ℕ) :
      substitute (glue (A ++ [1]) (1 :: B)) =
        glue (substitute (A ++ [1])) (substitute (1 :: B)) := by
    simp [substitute, glue, mu, List.append_assoc]
  simpa only [hL, ← hR] using h L.dropLast (R.drop 1)

private lemma profile_shift (m : ℕ) : substitute (profile m) = profile (m + 2) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hpar : (m + 2) % 2 = m % 2 := by omega
    by_cases hm : m % 2 = 0
    · rw [profile_even m hm, show m + 1 + 2 = (m + 2) + 1 by omega,
        profile_even (m + 2) (by omega), substitute, List.flatMap_append]
      exact congrArg₂ List.append ih ih
    · rw [profile_odd m hm, show m + 1 + 2 = (m + 2) + 1 by omega,
        profile_odd (m + 2) (by omega),
        substitute_glue (profile_last m) (profile_head m), ih]

private def block (k : ℕ) : List ℕ :=
  glue (profile (2 * k + 1)) (profile (2 * k + 2))

private lemma block_zero : block 0 = [1, 2, 2, 1] := by decide

private lemma block_shift (k : ℕ) : substitute (block k) = block (k + 1) := by
  rw [block, substitute_glue (profile_last _) (profile_head _), profile_shift, profile_shift, block]
  congr 2

private def start (k : ℕ) : ℕ := total (2 * k + 1) + 1

private lemma start_ge (k : ℕ) : 2 * k + 2 ≤ start k := by
  have := total_ge (2 * k + 1)
  unfold start
  omega

private lemma pair_total (k : ℕ) : total (2 * k + 2) = 2 * total (2 * k + 1) := by
  rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, total]
  simp [eps]

private lemma total_after_pair (k : ℕ) : total (2 * k + 1) = 2 * total (2 * k) + 1 := by
  have hp : (2 * k) % 2 = 0 := by omega
  simp [total, eps, hp]

private lemma start_step (k : ℕ) : start k + (block k).length = start (k + 1) := by
  rw [block, glue_len (profile_ne_nil _), profile_length, profile_length, Nat.add_sub_cancel]
  unfold start
  have hh : 2 * (k + 1) = 2 * k + 2 := by omega
  rw [total_after_pair (k + 1), hh, pair_total]
  omega

private lemma block_levels (k n : ℕ) (hl : start k ≤ n) (hu : n < start (k + 1))
    (p : Index) (hp : Grade n p) :
    p.level = (2 * k + 1) + 1 ∨ p.level = (2 * k + 1) + 2 := by
  have hmax := index_upper hp
  have hmin : 0 < p.level := by
    by_contra! h
    have := start_ge k
    rw [wt_low (by omega : p.level ≤ 1)] at hmax
    omega
  have hlow := index_lower hp hmin
  obtain ⟨j, hj⟩ : ∃ j, p.level = j + 1 := ⟨p.level - 1, by omega⟩
  rw [hj, wt_step] at hmax
  rw [hj, Nat.add_sub_cancel] at hlow
  have hj₁ : 2 * k + 1 ≤ j := by
    by_contra! h
    have hmono := total_mono (show j ≤ 2 * k by omega)
    rw [start, total_after_pair] at hl
    omega
  have hj₂ : j < (2 * k + 1) + 2 := by
    by_contra! h
    have hmono := total_mono (show 2 * (k + 1) + 1 ≤ j by omega)
    unfold start at hu
    omega
  omega

private lemma block_get (k x : ℕ) (hx : x < (block k).length) :
    a (start k + x) = (block k)[x] := by
  have hnext := start_step k
  let m := 2 * k + 1
  have hn : start k = total m + 1 := rfl
  have hm : total (m + 1) = 2 * total m := pair_total k
  have hlen : (profile m).length - 1 = total m := by simp
  have hhx : x < (glue (profile m) (profile (m + 1))).length := hx
  have htwo := block_levels k (start k + x) (by omega) (by omega)
  rw [a_two_layers m _ htwo, layer_card, layer_card, if_pos (by omega : total m + 1 ≤ start k + x),
    show start k + x - (total m + 1) = x by omega]
  change countAt m x + _ = (glue (profile m) (profile (m + 1)))[x]
  rcases lt_trichotomy x (total m) with h | rfl | h
  · rw [if_neg (by omega), add_zero, glue_left (by omega) hhx, profile_get]
  · have hmid := glue_middle (profile m) (profile (m + 1)) (by omega)
    have hmid' : (glue (profile m) (profile (m + 1)))[total m] = 2 := by
      simpa only [hlen] using hmid
    rw [if_pos (by omega), show start k + total m - (total (m + 1) + 1) = 0 by omega,
      count_total, count_zero, hmid']
  · have hright : x - ((profile m).length - 1) < (profile (m + 1)).length := by
      have hh := glue_len (profile_ne_nil (m + 1)) (L := profile m)
      omega
    rw [if_pos (by omega), count_outside h, zero_add, glue_right (by omega) hhx hright,
      profile_get, hlen]
    congr 1
    omega

private def blocks : ℕ → List ℕ
  | 0 => []
  | k + 1 => blocks k ++ block k

private lemma blocks_substitute (k : ℕ) : blocks (k + 1) = [1, 2, 2, 1] ++ substitute (blocks k) := by
  induction k with
  | zero => simp [blocks, block_zero, substitute]
  | succ k ih =>
    change blocks (k + 1) ++ block (k + 1) =
      [1, 2, 2, 1] ++ substitute (blocks k ++ block k)
    rw [ih, ← block_shift k, List.append_assoc]
    simp [substitute]

private lemma prefix_blocks (k : ℕ) : wordPrefix b (start k - 2) = blocks k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hstep := start_step k
    have hge := start_ge k
    have he : start (k + 1) - 2 = (start k - 2) + (block k).length := by omega
    rw [he, wordPrefix, List.range_add, List.map_append, ← wordPrefix, ih, blocks]
    congr 1
    apply List.ext_getElem
    · simp
    · intro x _ hx
      simp only [List.getElem_map, List.getElem_range]
      have h := block_get k x hx
      unfold b
      rw [show start k - 2 + x + 2 = start k + x by omega]
      exact h

private lemma prefixes_mono (w : ℕ → ℕ) {n m : ℕ} (h : n ≤ m) :
    wordPrefix w n <+: wordPrefix w m := by
  refine ⟨(List.range (m - n)).map (fun i => w (n + i)), ?_⟩
  conv_rhs => rw [show m = n + (m - n) by omega]
  simp [wordPrefix, List.range_add, List.map_map, Function.comp_def]

private lemma morphism_word : type_of% @OMA.S_oeis_a296299.main := by
  intro N
  let rhs := [1, 2, 2, 1] ++ (wordPrefix b N).flatMap mu
  change wordPrefix b rhs.length = rhs
  have hge := start_ge N
  obtain ⟨t, ht⟩ := prefixes_mono b (show N ≤ start N - 2 by omega)
  rw [prefix_blocks] at ht
  have h : rhs <+: blocks (N + 1) := by
    refine ⟨substitute t, ?_⟩
    rw [blocks_substitute, ← ht]
    simp [rhs, substitute]
  rw [← prefix_blocks] at h
  have hlen : rhs.length ≤ start (N + 1) - 2 := by
    simpa [wordPrefix] using h.length_le
  have hl := prefixes_mono b hlen
  have he : (wordPrefix b rhs.length).length = rhs.length := by simp [wordPrefix]
  rcases List.prefix_or_prefix_of_prefix hl h with h₁ | h₂
  · exact h₁.eq_of_length he
  · exact (h₂.eq_of_length he.symm).symm

end OMA.P_oeis_a296299

theorem OMA.solution : type_of% @OMA.S_oeis_a296299.main :=
  OMA.P_oeis_a296299.morphism_word
