import OMAStatements.S_oeis_a188553

namespace OMA.S_oeis_a188553
open Finset

private def col {n : ℕ} (h : Fin (n + 1)) (i : Fin n) : Fin 2 := if i.val < h.val then 1 else 0
private def ht {n : ℕ} (c : Fin n → Fin 2) : Fin (n + 1) :=
  ⟨(univ.filter (c · = 1)).card, by simpa using Nat.lt_succ_of_le (card_le_card (filter_subset (c · = 1) univ))⟩

private lemma col_ht {n : ℕ} (c : Fin n → Fin 2) (hc : Antitone c) (i : Fin n) : col (ht c) i = c i := by
  let S := univ.filter (c · = 1)
  by_cases hi : c i = 1
  · have := card_le_card (show Iic i ⊆ S from fun r hr => by
      have hle := hc (mem_Iic.1 hr); simp only [S, mem_filter, mem_univ, true_and]; rw [hi] at hle; omega)
    rw [Fin.card_Iic] at this
    simp [col, show i.val < (ht c).val by change i.val < S.card; omega, hi]
  · have := card_le_card (show S ⊆ Iio i from fun r hr => mem_Iio.2 <| by
      by_contra! h; have hle := hc h; rw [(mem_filter.1 hr).2] at hle; omega)
    rw [Fin.card_Iio] at this
    simp [col, show ¬ i.val < (ht c).val by change ¬ i.val < S.card; omega]; omega

private lemma col_anti {n : ℕ} (h : Fin (n + 1)) : Antitone (col h) := fun i r hir => by
  have : i.val ≤ r.val := hir; unfold col; split_ifs <;> omega

theorem sol : type_of% @OMA.S_oeis_a188553.main := by
  intro n k _ _
  let enc (w : Fin k → Fin (n + 1)) := fun i j => col (w j) i
  let dec (A : Fin n → Fin k → Fin 2) := fun j => ht (fun i => A i j)
  have ed (A : Fin n → Fin k → Fin 2) (hA : Avoids A) : enc (dec A) = A :=
    funext fun i => funext fun j => col_ht _ (hA.1 j) i
  refine Nat.card_congr ⟨fun A => ⟨dec A.1, fun j j' hj => ?_⟩, fun w => ⟨enc w.1, ?_⟩,
    fun A => Subtype.ext (ed A.1 A.2), fun w => Subtype.ext <| funext fun j => ?_⟩
  · obtain ⟨hh, hd⟩ := A.2.2 j j' hj
    have e (i j) : col (dec A.1 j) i = A.1 i j := congrFun (congrFun (ed A.1 A.2) i) j
    have hba : (dec A.1 j').val ≤ (dec A.1 j).val := by
      by_contra! h; have := hh ⟨(dec A.1 j).val, by omega⟩; simp [← e, col, h] at this
    have hdf : (dec A.1 j).val ≤ (dec A.1 j').val + 1 := by
      by_contra! h; have := (hd ⟨(dec A.1 j').val, by omega⟩ ⟨(dec A.1 j').val + 1, by omega⟩ rfl).2
      simp [← e, col, h] at this
    omega
  · refine ⟨fun j => col_anti (w.1 j), fun j j' hj => ?_⟩
    have h := w.2 j j' hj
    exact ⟨fun i => by unfold enc col; split_ifs <;> omega,
      fun i i' hi => by unfold enc col; split_ifs <;> constructor <;> omega⟩
  · apply Fin.ext; by_contra! he
    have h : col (dec (enc w.1) j) = col (w.1 j) := funext fun i => col_ht _ (col_anti (w.1 j)) i
    rcases lt_or_gt_of_ne he with hab | hba
    · have := congrFun h ⟨(dec (enc w.1) j).val, Nat.lt_of_lt_of_le hab (Nat.le_of_lt_succ (w.1 j).isLt)⟩
      simp [col, hab] at this
    · have := congrFun h ⟨(w.1 j).val, Nat.lt_of_lt_of_le hba (Nat.le_of_lt_succ (dec (enc w.1) j).isLt)⟩
      simp [col, hba] at this

end OMA.S_oeis_a188553

theorem OMA.solution : type_of% @OMA.S_oeis_a188553.main := OMA.S_oeis_a188553.sol
