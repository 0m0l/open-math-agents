import OMAReductions.R_mo_462058_R1_H2_R1

/-!
# Recovering the ordered reflected profile

Adapted from @bigdegenenergy's ordered-support argument in
reductions/mo-462058.R1.lean (Apache-2.0). Apply the recurrence to
the sum of the original and reflected observations, whose local weight
is the sum of the two pixel values. Reflection preserves corner observations
by @thomasharvey94's reflect theorem in the parent reduction.
-/

namespace SymWalk
open OMA.S_mo_462058 OMA.R_mo_462058_R1_H2_R1

private theorem sum_shift (c : ℕ) (s : Multiset ℕ) :
    (s.map (fun x => c + x)).sum = s.card * c + s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih, Nat.succ_mul]
      ac_rfl

private theorem sum_step (f : Vertex → Bool) (m : ℕ) (v : Vertex) :
    (walkSums f (m + 1) v).sum =
      (((neighbors v : List Vertex) : Multiset Vertex).map (fun w =>
        (walkSums f m w).card * (f v).toNat + (walkSums f m w).sum)).sum := by
  rw [walkSums, Multiset.map_bind, Multiset.sum_bind]
  simp only [sum_shift]

private theorem card_eq (f g : Vertex → Bool) (m : ℕ) (v : Vertex) :
    (walkSums f m v).card = (walkSums g m v).card := by
  induction m generalizing v with
  | zero =>
      by_cases hv : v = (0, 0) <;> simp [walkSums, hv]
  | succ m ih =>
      simp only [walkSums, Multiset.card_map, Multiset.card_bind, Function.comp_apply, ih]


private def weight (f : Vertex → Bool) (v : Vertex) :=
  (f v).toNat + (f v.swap).toNat

private def total (f : Vertex → Bool) (m : ℕ) (v : Vertex) :=
  (walkSums f m v).sum + (walkSums (fun x => f x.swap) m v).sum

private lemma step (f : Vertex → Bool) (m : ℕ) (v : Vertex) :
    total f (m+1) v =
      ((↑(neighbors v) : Multiset Vertex).map (fun w =>
        (walkSums f m w).card * weight f v + total f m w)).sum := by
  unfold total weight
  rw [sum_step, sum_step]
  simp only [card_eq (fun x => f x.swap) f, Nat.mul_add, Multiset.sum_map_add]
  ac_rfl

-- A vertex of positive rank has a bidirectional step to the preceding rank.
private theorem predecessor {d : ℕ} {v : Vertex} (hv : v.1 + v.2 = d + 1) :
    ∃ w : Vertex, w.1 + w.2 = d ∧ w ∈ neighbors v ∧ v ∈ neighbors w := by
  rcases v with ⟨x, y⟩
  change x + y = d + 1 at hv
  cases x with
  | zero =>
      have hy : y = d + 1 := by omega
      subst y
      exact ⟨(0, d), by simp, by simp [neighbors], by simp [neighbors]⟩
  | succ x =>
      refine ⟨(x, y), ?_, by simp [neighbors], by simp [neighbors]⟩
      change x + y = d
      omega

private theorem zero_rank {v : Vertex} (hv : v.1 + v.2 = 0) : v = (0, 0) := by
  exact Prod.ext (by simp; omega) (by simp; omega)

private theorem return_exists (f : Vertex → Bool) (d : ℕ) (v : Vertex)
    (hv : v.1 + v.2 = d) : ∃ s, s ∈ walkSums f d v := by
  induction d generalizing v with
  | zero =>
      obtain rfl := zero_rank hv
      exact ⟨(f (0, 0)).toNat, by simp [walkSums]⟩
  | succ d ih =>
      obtain ⟨w, hr, hw, _⟩ := predecessor hv
      obtain ⟨s, hs⟩ := ih w hr
      rw [walkSums]
      exact ⟨(f v).toNat + s,
        Multiset.mem_map.mpr ⟨s, Multiset.mem_bind.mpr ⟨w, Multiset.mem_coe.mpr hw, hs⟩, rfl⟩⟩


private theorem sum_mono {f g : Vertex → Bool} (hfg : ∀ v, weight f v ≤ weight g v)
    (m : ℕ) (v : Vertex) : total f m v ≤ total g m v := by
  induction m generalizing v with
  | zero =>
      by_cases hv : v = (0, 0)
      · simpa [total, weight, walkSums, hv] using hfg v
      · simp [total, walkSums, hv]
  | succ m ih =>
      rw [step, step]
      apply Multiset.sum_map_le_sum_map
      intro w _
      rw [card_eq f g m w]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (hfg v)) (ih w)

private theorem sum_step_strict {f g : Vertex → Bool}
    (hfg : ∀ v, weight f v ≤ weight g v) {v w : Vertex} {m : ℕ}
    (hw : w ∈ neighbors v)
    (hs : total f m w < total g m w ∨
      (0 < (walkSums g m w).card ∧ weight f v < weight g v)) :
    total f (m + 1) v < total g (m + 1) v := by
  rw [step, step]
  apply Multiset.sum_lt_sum
  · intro u _
    rw [card_eq f g m u]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (hfg v)) (sum_mono hfg m u)
  · refine ⟨w, Multiset.mem_coe.mpr hw, ?_⟩
    rw [card_eq f g m w]
    rcases hs with hs | ⟨hp, hv⟩
    · exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ (hfg v)) hs
    · exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hv hp) (sum_mono hfg m w)

private theorem strict_on_return {f g : Vertex → Bool}
    (hfg : ∀ v, weight f v ≤ weight g v) {v : Vertex} (hv : weight f v < weight g v) :
    total f (v.1 + v.2) v < total g (v.1 + v.2) v := by
  cases hd : v.1 + v.2 with
  | zero =>
      obtain rfl := zero_rank hd
      simpa [total, weight, walkSums] using hv
  | succ d =>
      obtain ⟨w, hr, hw, _⟩ := predecessor hd
      obtain ⟨s, hs⟩ := return_exists g d w hr
      exact sum_step_strict hfg hw (Or.inr ⟨Multiset.card_pos_iff_exists_mem.mpr ⟨s, hs⟩, hv⟩)

private theorem strict_extend {f g : Vertex → Bool}
    (hfg : ∀ v, weight f v ≤ weight g v) (d : ℕ) (v : Vertex) (m : ℕ)
    (hv : v.1 + v.2 = d) (hs : total f m v < total g m v) :
    total f (m + d) (0, 0) < total g (m + d) (0, 0) := by
  induction d generalizing v m with
  | zero =>
      obtain rfl := zero_rank hv
      simpa using hs
  | succ d ih =>
      obtain ⟨w, hr, _, hw⟩ := predecessor hv
      simpa only [show m + 1 + d = m + (d + 1) by omega] using
        ih w (m + 1) hr (sum_step_strict hfg hw (Or.inl hs))


end SymWalk
open SymWalk OMA.S_mo_462058 OMA.R_mo_462058_R1_H2_R1

theorem OMA.solution : OMA.R_mo_462058_R1_H2_R1.H1 := by
  intro f g h he v
  apply (h v).eq_of_not_lt
  intro hl
  have hs := strict_extend (f := f) (g := g) h (v.1+v.2) v (v.1+v.2) rfl
    (strict_on_return (f := f) (g := g) h (v := v) hl)
  have e := he (v.1+v.2)
  simp only [← Nat.cast_multiset_sum, Nat.cast_inj] at e
  simp only [total, ← two_mul, reflect, Prod.swap_prod_mk, e, lt_self_iff_false] at hs
