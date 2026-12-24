import OMAReductions.R_oeis_a333398_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a333398_R1.H1 := by
  have hbound : ∀ L : List ℤ, ∃ B : ℕ, ∀ d ∈ L, d < (B : ℤ) := by
    intro L
    induction L with
    | nil => exact ⟨0, by simp⟩
    | cons d t ih =>
      obtain ⟨B, hB⟩ := ih
      refine ⟨B + d.toNat + 1, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with h | h
      · have := Int.self_le_toNat d
        rw [h]
        omega
      · have := hB x h
        omega
  have he : ∀ B : ℕ, OMA.S_oeis_a333398.e (2 * (B + 1)) = (B : ℤ) + 1 := by
    intro B
    unfold OMA.S_oeis_a333398.e
    rw [if_neg (show 2 * (B + 1) ≠ 0 by omega), if_neg (show ¬ (2 * (B + 1) % 2 = 1) by omega)]
    first
      | omega
      | (push_cast; omega)
  have hne : ∀ L : List ℤ, ({k : ℕ | OMA.S_oeis_a333398.e k ∉ L ∧
      L.sum + OMA.S_oeis_a333398.e k ∉ OMA.S_oeis_a333398.psums L} : Set ℕ).Nonempty := by
    intro L
    obtain ⟨B, hB⟩ := hbound (L ++ (OMA.S_oeis_a333398.psums L).map (fun x => x - L.sum))
    refine ⟨2 * (B + 1), ?_⟩
    show OMA.S_oeis_a333398.e (2 * (B + 1)) ∉ L ∧
      L.sum + OMA.S_oeis_a333398.e (2 * (B + 1)) ∉ OMA.S_oeis_a333398.psums L
    rw [he B]
    constructor
    · intro hm
      have := hB _ (List.mem_append.mpr (Or.inl hm))
      omega
    · intro hm
      have h1 : L.sum + ((B : ℤ) + 1) - L.sum < (B : ℤ) :=
        hB _ (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨_, hm, rfl⟩)))
      omega
  have hs : ∀ n : ℕ, OMA.S_oeis_a333398.terms (n + 1) =
      OMA.S_oeis_a333398.terms n ++ [OMA.S_oeis_a333398.nextTerm (OMA.S_oeis_a333398.terms n)] :=
    fun n => rfl
  have hlen : ∀ n : ℕ, (OMA.S_oeis_a333398.terms n).length = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [hs, List.length_append, ih, List.length_singleton]
  have ha400 : ∀ n : ℕ, OMA.S_oeis_a333398.a400 (n + 1) =
      OMA.S_oeis_a333398.nextTerm (OMA.S_oeis_a333398.terms n) := by
    intro n
    show (OMA.S_oeis_a333398.terms (n + 1)).getD (n + 1 - 1) 0 = _
    rw [hs, Nat.add_sub_cancel, List.getD_eq_getElem?_getD]
    have hl := hlen n
    have hle : (OMA.S_oeis_a333398.terms n).length ≤ n := le_of_eq hl
    first
      | (rw [List.getElem?_append_right hle, hl, Nat.sub_self]; rfl)
      | simp [List.getElem?_append_right, hl]
  have ha : ∀ n : ℕ, OMA.S_oeis_a333398.a n = (OMA.S_oeis_a333398.terms n).sum := by
    intro n
    induction n with
    | zero =>
      show ∑ i ∈ Finset.range 0, OMA.S_oeis_a333398.a400 (i + 1) = ([] : List ℤ).sum
      simp
    | succ n ih =>
      show ∑ i ∈ Finset.range (n + 1), OMA.S_oeis_a333398.a400 (i + 1) = _
      rw [Finset.sum_range_succ]
      rw [show ∑ i ∈ Finset.range n, OMA.S_oeis_a333398.a400 (i + 1) = OMA.S_oeis_a333398.a n from rfl,
        ih, ha400, hs, List.sum_append, List.sum_singleton]
  have hpre : ∀ m d : ℕ, (OMA.S_oeis_a333398.terms (m + d)).take m = OMA.S_oeis_a333398.terms m := by
    intro m d
    induction d with
    | zero =>
      show (OMA.S_oeis_a333398.terms m).take m = _
      first
        | exact List.take_of_length_le (le_of_eq (hlen m))
        | simp [hlen]
    | succ d ih =>
      show (OMA.S_oeis_a333398.terms (m + d + 1)).take m = _
      rw [hs]
      have hl := hlen (m + d)
      have hle : m ≤ (OMA.S_oeis_a333398.terms (m + d)).length := by
        rw [hl]
        omega
      first
        | (rw [List.take_append_of_le_length hle]; exact ih)
        | simp [List.take_append_of_le_length, hle, ih]
  have hpsum : ∀ j i : ℕ, i < j → (OMA.S_oeis_a333398.terms (i + 1)).sum ∈
      OMA.S_oeis_a333398.psums (OMA.S_oeis_a333398.terms j) := by
    intro j i hij
    refine List.mem_map.mpr ⟨i, List.mem_range.mpr (by rw [hlen]; exact hij), ?_⟩
    show ((OMA.S_oeis_a333398.terms j).take (i + 1)).sum = _
    obtain ⟨d, rfl⟩ : ∃ d, j = i + 1 + d := ⟨j - (i + 1), by omega⟩
    rw [hpre]
  have hfresh : ∀ j : ℕ, (OMA.S_oeis_a333398.terms j).sum +
      OMA.S_oeis_a333398.nextTerm (OMA.S_oeis_a333398.terms j) ∉
        OMA.S_oeis_a333398.psums (OMA.S_oeis_a333398.terms j) := by
    intro j
    obtain ⟨-, h2⟩ := Nat.sInf_mem (hne (OMA.S_oeis_a333398.terms j))
    exact h2
  have hP : ∀ j : ℕ, (OMA.S_oeis_a333398.terms (j + 1)).sum =
      (OMA.S_oeis_a333398.terms j).sum + OMA.S_oeis_a333398.nextTerm (OMA.S_oeis_a333398.terms j) := by
    intro j
    rw [hs, List.sum_append, List.sum_singleton]
  have hlt : ∀ i j : ℕ, i < j →
      (OMA.S_oeis_a333398.terms (i + 1)).sum ≠ (OMA.S_oeis_a333398.terms (j + 1)).sum := by
    intro i j h heq
    apply hfresh j
    rw [← hP j, ← heq]
    exact hpsum j i h
  intro i j hij
  have hij' : OMA.S_oeis_a333398.a (i + 1) = OMA.S_oeis_a333398.a (j + 1) := hij
  rw [ha, ha] at hij'
  by_contra hne'
  rcases Nat.lt_or_gt_of_ne hne' with h | h
  · exact hlt i j h hij'
  · exact hlt j i h hij'.symm
