import OMAReductions.R_oeis_a331022_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

namespace A331022Proof

private theorem sum_small (r : ℕ) :
    2 * (Finset.Icc 1 r).sum id = r * (r + 1) := by
  have he : Finset.Icc 1 r = (Finset.range (r + 1)).erase 0 := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]
    omega
  have hz : 0 ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
  have hs := Finset.sum_erase_add (Finset.range (r + 1)) (fun i : ℕ => i) hz
  have ht := Finset.sum_range_id_mul_two (r + 1)
  rw [he]
  change 2 * ((Finset.range (r + 1)).erase 0).sum (fun i : ℕ => i) = _
  simp only [add_zero] at hs
  simp only [Nat.add_sub_cancel] at ht
  nlinarith

private theorem rem_big {k : ℕ} (hk : 16 ≤ k) {s : Finset ℕ}
    (hs : s ⊆ Finset.Icc 1 (Nat.sqrt k)) :
    Nat.sqrt k < k - s.sum id := by
  have hb : s.sum id ≤ (Finset.Icc 1 (Nat.sqrt k)).sum id :=
    Finset.sum_le_sum_of_subset_of_nonneg hs (by intros; exact Nat.zero_le _)
  have hd := sum_small (Nat.sqrt k)
  have hr : 4 ≤ Nat.sqrt k := Nat.le_sqrt.mpr (by omega)
  have hsq := Nat.sqrt_le k
  have hm := Nat.mul_le_mul_left (Nat.sqrt k) hr
  have hh : 2 * (Finset.Icc 1 (Nat.sqrt k)).sum id + 2 * Nat.sqrt k < 2 * k := by
    nlinarith
  omega

private def part (k : ℕ) (hk : 16 ≤ k) (s : Finset ℕ)
    (hs : s ⊆ Finset.Icc 1 (Nat.sqrt k)) : Nat.Partition k :=
  ⟨(k - s.sum id) ::ₘ s.val, by
    intro i hi
    rcases Multiset.mem_cons.mp hi with h | h
    · subst i
      have := rem_big hk hs
      omega
    · exact (Finset.mem_Icc.mp (hs h)).1
  , by
    rw [Multiset.sum_cons]
    have := rem_big hk hs
    change k - s.sum id + s.val.sum = k
    have he : s.val.sum = s.sum id := by
      change s.val.sum = (s.val.map id).sum
      rw [Multiset.map_id]
    rw [he]
    omega⟩

private theorem part_nodup {k : ℕ} (hk : 16 ≤ k) (s : Finset ℕ)
    (hs : s ⊆ Finset.Icc 1 (Nat.sqrt k)) : (part k hk s hs).parts.Nodup := by
  apply Multiset.nodup_cons.mpr
  refine ⟨?_, s.nodup⟩
  intro h
  have hl := (Finset.mem_Icc.mp (hs h)).2
  have := rem_big hk hs
  omega

private def embed (k : ℕ) (hk : 16 ≤ k) :
    ↥((Finset.Icc 1 (Nat.sqrt k)).powerset) → ↥(Nat.Partition.distincts k) :=
  fun s => ⟨part k hk s.val (Finset.mem_powerset.mp s.property), by
    simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
    exact part_nodup hk s.val (Finset.mem_powerset.mp s.property)⟩

private theorem recover {k : ℕ} (hk : 16 ≤ k) (s : Finset ℕ)
    (hs : s ⊆ Finset.Icc 1 (Nat.sqrt k)) :
    ((part k hk s hs).parts.filter (fun i => i ≤ Nat.sqrt k)) = s.val := by
  have hb := rem_big hk hs
  have hf : s.val.filter (fun i => i ≤ Nat.sqrt k) = s.val :=
    Multiset.filter_eq_self.mpr (by
      intro i hi
      exact (Finset.mem_Icc.mp (hs hi)).2)
  change Multiset.filter (fun i => i ≤ Nat.sqrt k)
    ((k - s.sum id) ::ₘ s.val) = s.val
  rw [Multiset.filter_cons, if_neg (not_le.mpr hb), hf]
  simp

theorem bound (k : ℕ) (hk : 16 ≤ k) :
    2 ^ (Nat.sqrt k) ≤ (Nat.Partition.distincts k).card := by
  have hinj : Function.Injective (embed k hk) := by
    intro s t h
    apply Subtype.ext
    apply Finset.val_injective
    have he := congrArg (fun p : ↥(Nat.Partition.distincts k) =>
      p.val.parts.filter (fun i => i ≤ Nat.sqrt k)) h
    change (part k hk s.val (Finset.mem_powerset.mp s.property)).parts.filter _ =
      (part k hk t.val (Finset.mem_powerset.mp t.property)).parts.filter _ at he
    rw [recover, recover] at he
    exact he
  have hc := Fintype.card_le_of_injective (embed k hk) hinj
  simpa [Fintype.card_coe, Finset.card_powerset, Nat.card_Icc] using hc

end A331022Proof

theorem OMA.solution : OMA.R_oeis_a331022_R1.H1 := by
  intro k hk
  have h : 2 ^ Nat.sqrt k ≤ Fintype.card ↥(Nat.Partition.distincts k) := by
    simpa using A331022Proof.bound k hk
  exact ⟨(Fin.castLEEmb h).trans (Fintype.equivFin _).symm.toEmbedding⟩
