import OMAReductions.R_mo_120027_R1

/-! Agent: codex
Model: gpt-6.2-astra
-/

namespace OMA.R_mo_120027_R1
open OMA.S_mo_120027

private theorem walkAppend {n : ℕ} {a : Fin n → Fin n → Prop}
    {u v w : Fin n} {k l : ℕ} (h : Walk a u v k) (g : Walk a v w l) :
    Walk a u w (k + l) := by
  induction h with
  | nil => simpa using g
  | step huv hvw ih =>
    simpa [Nat.succ_add] using Walk.step huv (ih g)

private theorem walkExists {n d : ℕ} (a : Fin n → Fin n → Prop)
    (hd : 0 < d) (ho : ∀ v, d ≤ outdegree a v) (k : ℕ) (v : Fin n) :
    ∃ w, Walk a v w k := by
  classical
  induction k generalizing v with
  | zero => exact ⟨v, Walk.nil v⟩
  | succ k ih =>
    have hp : 0 < (Finset.univ.filter (a v)).card := lt_of_lt_of_le hd (ho v)
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hp
    obtain ⟨u, hu⟩ := ih w
    exact ⟨u, Walk.step (Finset.mem_filter.mp hw).2 hu⟩

set_option maxHeartbeats 1500000 in
private theorem h1 : ∀ (n m d : ℕ), 0 < n → 0 < m → FeasibleOutdegree n m d →
    d * (2 * m - 1) < m * n := by
  classical
  rintro n m d hn hm ⟨a, hloop, hclosed, ho⟩
  by_cases hd : d = 0
  · subst d
    simpa using Nat.mul_pos hm hn
  have hd' : 0 < d := Nat.pos_of_ne_zero hd
  by_cases hm1 : m = 1
  · subst m
    let v : Fin n := ⟨0, hn⟩
    have he : Finset.univ.filter (a v) ≠ Finset.univ := by
      intro he
      have hv : v ∈ Finset.univ.filter (a v) := he.symm ▸ Finset.mem_univ v
      exact hloop v (Finset.mem_filter.mp hv).2
    have hl : (Finset.univ.filter (a v)).card < n := by
      simpa using Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, he⟩)
    have hv : d ≤ (Finset.univ.filter (a v)).card := ho v
    simpa using lt_of_le_of_lt hv hl
  have hm2 : 2 ≤ m := by omega
  let ins := fun v : Fin n => Finset.univ.filter (fun u => a u v)
  let outs := fun v : Fin n => Finset.univ.filter (a v)
  have hs : (∑ v, (ins v).card) = ∑ v, (outs v).card := by
    dsimp only [ins, outs]
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
  have hlow : n * d ≤ ∑ v, (outs v).card := by
    have h : (∑ _v : Fin n, d) ≤ ∑ v, (outs v).card :=
      Finset.sum_le_sum (fun v _ => ho v)
    simpa using h
  have hi : ∃ v, d ≤ (ins v).card := by
    by_contra! h
    have hh : (∑ v, (ins v).card) < ∑ _v : Fin n, d :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun v _ => h v)
    rw [hs] at hh
    simp at hh
    omega
  obtain ⟨v, hv⟩ := hi
  have hbound : 2 * d ≤ n := by
    by_contra! hbig
    obtain ⟨u, hu⟩ := walkExists a hd' ho (m-2) v
    have hu' : d ≤ (outs u).card := ho u
    have hinter : (outs u ∩ ins v).Nonempty := by
      apply Finset.card_pos.mp
      have hc := Finset.card_union_add_card_inter (outs u) (ins v)
      have hc' := Finset.card_le_univ (outs u ∪ ins v)
      simp only [Fintype.card_fin] at hc'
      omega
    obtain ⟨w, hw⟩ := hinter
    obtain ⟨hw1, hw2⟩ := Finset.mem_inter.mp hw
    have hw1' : a u w := (Finset.mem_filter.mp hw1).2
    have hw2' : a w v := (Finset.mem_filter.mp hw2).2
    have h2 : Walk a u v 2 := Walk.step hw1' (Walk.step hw2' (Walk.nil v))
    have hwk := walkAppend hu h2
    apply hclosed v
    simpa only [show m-2+2=m by omega] using hwk
  have hsub : 2 * m - 1 + 1 = 2 * m := by omega
  have hmul := Nat.mul_le_mul_left m hbound
  nlinarith


end OMA.R_mo_120027_R1

theorem OMA.solution : OMA.R_mo_120027_R1.H1 := OMA.R_mo_120027_R1.h1
