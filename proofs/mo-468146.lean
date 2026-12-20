import OMAStatements.S_mo_468146
import Mathlib

open Finset

theorem Ymem {α : Type*} [DecidableEq α] (S T : Finset α) :
    T ∈ OMA.S_mo_468146.columns S ↔ T.Nonempty ∧ T ⊆ S := by
  simp [OMA.S_mo_468146.columns, Finset.nonempty_iff_ne_empty, and_comm]

theorem Yuniq {β : Type*} (s : Finset β) : s.card = 1 ↔ ∃! T, T ∈ s := by
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨T, rfl⟩; exact ⟨T, mem_singleton_self T, fun y hy => mem_singleton.1 hy⟩
  · rintro ⟨T, hT, hu⟩
    exact ⟨T, ext fun y => ⟨fun hy => mem_singleton.2 (hu y hy), fun hy => (mem_singleton.1 hy) ▸ hT⟩⟩

theorem Ycnt {α : Type*} [DecidableEq α] (C : Finset (Finset α)) (x : Finset α → Bool) (a : α) :
    (∑ T ∈ C, if x T = true ∧ a ∈ T then (1 : ℕ) else 0) =
      ((C.filter (fun T => x T = true)).filter (fun T => a ∈ T)).card := by
  rw [Finset.sum_boole, Finset.filter_filter]; simp

theorem Ycard {α : Type*} [DecidableEq α] (C : Finset (Finset α)) (x : Finset α → Bool) :
    (∑ T ∈ C, if x T = true then (1 : ℕ) else 0) = (C.filter (fun T => x T = true)).card := by
  rw [Finset.sum_boole]; simp

theorem Ysum {α : Type*} [DecidableEq α] (C : Finset (Finset α)) (x : Finset α → Bool)
    (f : Finset α → ℝ) :
    (∑ T ∈ C, if x T = true then f T else 0) = ∑ T ∈ C.filter (fun T => x T = true), f T := by
  rw [Finset.sum_filter]

theorem Yfilt {α : Type*} [DecidableEq α] (C P : Finset (Finset α)) (h : P ⊆ C) :
    C.filter (fun T => decide (T ∈ P) = true) = P := by
  ext T; simp only [mem_filter, decide_eq_true_eq]
  exact ⟨fun h' => h'.2, fun h' => ⟨h h', h'⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_468146.main := by
  intro α _ S g z u D
  classical
  let C := OMA.S_mo_468146.columns S
  have hPC : ∀ P, OMA.S_mo_468146.PartitionOK S g z D P → P ⊆ C :=
    fun P hP T hT => (Ymem S T).2 (hP.1 T hT)
  let toF : {P // OMA.S_mo_468146.PartitionOK S g z D P} →
      {x // OMA.S_mo_468146.BinaryOK S g z D x} := fun P =>
    ⟨fun T => decide (T ∈ P.1), by
      have hf := Yfilt C P.1 (hPC P.1 P.2)
      obtain ⟨h1, h2, h3, h4⟩ := P.2
      refine ⟨fun T hT => hPC P.1 P.2 (by simpa using hT), fun a ha => ?_, ?_, ?_⟩
      · rw [Ycnt, hf, Yuniq]
        obtain ⟨T, hT, hu⟩ := h2 a ha
        exact ⟨T, mem_filter.2 hT, fun y hy => hu y (mem_filter.1 hy)⟩
      · rw [Ycard, hf, h3]
      · rw [Ysum, hf]; exact h4⟩
  let invF : {x // OMA.S_mo_468146.BinaryOK S g z D x} →
      {P // OMA.S_mo_468146.PartitionOK S g z D P} := fun x =>
    ⟨C.filter (fun T => x.1 T = true), by
      obtain ⟨h1, h2, h3, h4⟩ := x.2
      refine ⟨fun T hT => (Ymem S T).1 (mem_filter.1 hT).1, fun a ha => ?_, ?_, ?_⟩
      · have := h2 a ha
        rw [Ycnt, Yuniq] at this
        obtain ⟨T, hT, hu⟩ := this
        exact ⟨T, mem_filter.1 hT, fun y hy => hu y (mem_filter.2 hy)⟩
      · rw [← Ycard]; exact h3
      · rw [← Ysum]; exact h4⟩
  refine ⟨⟨toF, invF, fun P => ?_, fun x => ?_⟩, fun P => ⟨fun T => ?_, ?_, ?_⟩⟩
  · apply Subtype.ext
    exact Yfilt C P.1 (hPC P.1 P.2)
  · apply Subtype.ext
    funext T
    show decide (T ∈ C.filter (fun T => x.1 T = true)) = x.1 T
    by_cases hx : x.1 T = true
    · have hc : T ∈ C := x.2.1 T hx
      simp [hx, hc]
    · simp [hx]
  · show decide (T ∈ P.1) = true ↔ T ∈ P.1
    simp
  · show (∑ T ∈ C, if decide (T ∈ P.1) = true then z T else 0) = _
    rw [Ysum, Yfilt C P.1 (hPC P.1 P.2)]
  · show (∑ T ∈ C, if decide (T ∈ P.1) = true then u T else 0) = _
    rw [Ysum, Yfilt C P.1 (hPC P.1 P.2)]
