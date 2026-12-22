import OMAStatements.S_mo_152652
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_152652.main := by
  refine ⟨⟨Nat.succ_injective, Nat.succ_ne_zero, ?_, fun x => rfl, fun x y => rfl,
    fun x => rfl, fun x y => rfl⟩, ?_⟩
  · intro x
    induction x with
    | zero => exact Relation.ReflTransGen.refl
    | succ n ih => exact ih.tail rfl
  · intro A z s add mul h
    obtain ⟨hinj, hne, hreach, ha0, has, hm0, hms⟩ := h
    obtain ⟨f, f0, fs⟩ : ∃ f : ℕ → A, f 0 = z ∧ ∀ n, f (n+1) = s (f n) :=
      ⟨fun n => s^[n] z, rfl, fun n => Function.iterate_succ_apply' s n z⟩
    have finj : Function.Injective f := by
      intro m
      induction m with
      | zero =>
        intro n hmn
        cases n with
        | zero => rfl
        | succ n => rw [fs, f0] at hmn; exact absurd hmn.symm (hne _)
      | succ m ih =>
        intro n hmn
        cases n with
        | zero => rw [fs, f0] at hmn; exact absurd hmn (hne _)
        | succ n => rw [fs, fs] at hmn; rw [ih (hinj hmn)]
    have fsurj : Function.Surjective f := by
      intro x
      induction hreach x with
      | refl => exact ⟨0, f0⟩
      | tail _ hb ih =>
        obtain ⟨n, hn⟩ := ih
        exact ⟨n+1, by rw [fs, hn]; exact hb⟩
    have fadd : ∀ m n, f (m+n) = add (f m) (f n) := by
      intro m n
      induction n with
      | zero => rw [Nat.add_zero, f0, ha0]
      | succ n ih => rw [← Nat.add_assoc, fs, fs, ih, has]
    have fmul : ∀ m n, f (m*n) = mul (f m) (f n) := by
      intro m n
      induction n with
      | zero => rw [Nat.mul_zero, f0, hm0]
      | succ n ih => rw [Nat.mul_succ, fadd, ih, fs, hms]
    refine ⟨Equiv.ofBijective f ⟨finj, fsurj⟩, ⟨f0, fs, fadd, fmul⟩, ?_⟩
    rintro e' ⟨h0, hs, -, -⟩
    apply Equiv.ext
    intro n
    induction n with
    | zero => rw [h0]; exact f0.symm
    | succ n ih => rw [hs, ih]; exact (fs n).symm
