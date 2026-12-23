import OMAStatements.S_mo_156947
import Mathlib

open OMA.S_mo_156947

theorem OMA.mo156947_run {α : Type} (test : α → Bool) (l : List α) :
    run test l = (l.all test, l.length) := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [run, ih]

theorem OMA.mo156947_len_prod {α β : Type} (l1 : List α) (l2 : List β) :
    (l1.product l2).length = l1.length * l2.length := by
  induction l1 with
  | nil => simp [List.product]
  | cons a l ih =>
    simp only [List.product, List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons] at ih ⊢
    rw [ih]; ring

theorem OMA.mo156947_mem (n : ℕ) (op : Op n) : op ∈ program n := by
  rcases op with a | a | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
    simp [program, List.mem_product]

theorem OMA.mo156947_all {n : ℕ} (t : Op n → Bool) :
    (program n).all t = true ↔ ∀ op, t op = true := by
  rw [List.all_eq_true]
  exact ⟨fun h op => h op (OMA.mo156947_mem n op), fun h op _ => h op⟩

theorem OMA.mo156947_verify {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Cert n) :
    (verify G C).1 = true ↔
      (∀ a, C.2.2 C.1 a = a ∧ C.2.2 a C.1 = a) ∧
      (∀ a, C.2.2 (C.2.1 a) a = C.1 ∧ C.2.2 a (C.2.1 a) = C.1) ∧
      (∀ a b c, C.2.2 (C.2.2 a b) c = C.2.2 a (C.2.2 b c)) ∧
      (∀ a b c, (G.Adj (C.2.2 a b) (C.2.2 a c) ↔ G.Adj b c)) := by
  unfold verify
  rw [OMA.mo156947_run, OMA.mo156947_all]
  constructor
  · intro h
    refine ⟨fun a => ?_, fun a => ?_, fun a b c => ?_, fun a b c => ?_⟩
    · simpa [localTest] using h (Sum.inl a)
    · simpa [localTest] using h (Sum.inr (Sum.inl a))
    · simpa [localTest] using h (Sum.inr (Sum.inr (Sum.inl (a, b, c))))
    · simpa [localTest] using h (Sum.inr (Sum.inr (Sum.inr (a, b, c))))
  · rintro ⟨h1, h2, h3, h4⟩ op
    rcases op with a | a | ⟨a, b, c⟩ | ⟨a, b, c⟩
    · simpa [localTest] using h1 a
    · simpa [localTest] using h2 a
    · simpa [localTest] using h3 a b c
    · simpa [localTest] using h4 a b c

theorem OMA.solution : type_of% @OMA.S_mo_156947.main := by
  refine ⟨?_, ?_⟩
  · intro n G ask hask
    cases n with
    | zero => simp [vtAlg]
    | succ k =>
      simp only [vtAlg, OMA.mo156947_run, List.length_finRange, Nat.add_sub_cancel, true_and]
      rw [List.all_eq_true]
      constructor
      · intro h v w
        have h0 : ∀ v : Fin (k + 1), RootIso G 0 v := by
          intro v
          cases v using Fin.cases with
          | zero => exact ⟨SimpleGraph.Iso.refl, rfl⟩
          | succ i => exact (hask 0 i.succ).mp (h i (List.mem_finRange i))
        obtain ⟨f, hf⟩ := h0 v
        obtain ⟨g, hg⟩ := h0 w
        refine ⟨f.symm.trans g, ?_⟩
        simp [← hf, hg]
      · intro h i _
        exact (hask 0 i.succ).mpr (h 0 i.succ)
  · intro n G _
    refine ⟨fun C => ⟨?_, ?_⟩, ?_⟩
    · simp [words, OMA.mo156947_len_prod]; ring
    · unfold verify
      rw [OMA.mo156947_run]
      simp [program, OMA.mo156947_len_prod]; ring
    · constructor
      · rintro ⟨K, g, f, S, h1S, hsymm, hadj⟩
        letI := g
        refine ⟨(f.symm 1, fun a => f.symm (f a)⁻¹, fun a b => f.symm (f a * f b)), ?_⟩
        rw [OMA.mo156947_verify]
        refine ⟨fun a => ?_, fun a => ?_, fun a b c => ?_, fun a b c => ?_⟩
        · simp
        · simp
        · simp [mul_assoc]
        · rw [hadj, hadj]
          simp only [Equiv.apply_symm_apply]
          rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
      · rintro ⟨⟨e, inv, m⟩, hC⟩
        rw [OMA.mo156947_verify] at hC
        obtain ⟨h1, h2, h3, h4⟩ := hC
        simp only at h1 h2 h3 h4
        let g : Group (Fin n) :=
          { mul := m
            one := e
            inv := inv
            div := fun a b => m a (inv b)
            div_eq_mul_inv := fun _ _ => rfl
            mul_assoc := h3
            one_mul := fun a => (h1 a).1
            mul_one := fun a => (h1 a).2
            inv_mul_cancel := fun a => (h2 a).1 }
        refine ⟨Fin n, g, Equiv.refl _, {s | G.Adj e s}, ?_⟩
        letI := g
        refine ⟨?_, ?_, ?_⟩
        · change ¬ G.Adj e e
          exact G.irrefl
        · intro a
          change G.Adj e a ↔ G.Adj e (inv a)
          have := h4 (inv a) e a
          rw [(h1 (inv a)).2, (h2 a).1] at this
          rw [← this]
          exact ⟨fun h => h.symm, fun h => h.symm⟩
        · intro x y
          change G.Adj x y ↔ G.Adj e (m (inv x) y)
          have := h4 (inv x) x y
          rw [(h2 x).1] at this
          exact this.symm
