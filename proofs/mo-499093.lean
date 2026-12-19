import OMAStatements.S_mo_499093

open OMA.S_mo_499093

namespace OMA.P_mo_499093

lemma lawL {A : Type u} {M : Algebra A} (h : Models M) (a : A) :
    M.add M.zero a = a := by
  simpa [Term.eval] using h (.add .zero x, x) (by simp [equations]) ![a,a,a]

lemma lawR {A : Type u} {M : Algebra A} (h : Models M) (a : A) :
    M.add a M.zero = a := by
  simpa [Term.eval] using h (.add x .zero, x) (by simp [equations]) ![a,a,a]

lemma lawAssoc {A : Type u} {M : Algebra A} (h : Models M) (a b c : A) :
    M.add (M.add a b) c = M.add a (M.add b c) := by
  simpa [Term.eval] using h (.add (.add x y) z, .add x (.add y z))
    (by simp [equations]) ![a,b,c]

lemma lawComm {A : Type u} {M : Algebra A} (h : Models M) (a b : A) :
    M.sup a b = M.sup b a := by
  simpa [Term.eval] using h (.sup x y, .sup y x) (by simp [equations]) ![a,b,a]

lemma lawLe {A : Type u} {M : Algebra A} (h : Models M) (a b : A) :
    M.sup a (M.add a b) = M.add a b := by
  simpa [Term.eval] using h (.sup x (.add x y), .add x y)
    (by simp [equations]) ![a,b,a]

lemma powOne {A : Type u} {M : Algebra A} (h : Models M) (a : A) :
    power M a 1 = a := lawL h a

lemma powSum {A : Type u} {M : Algebra A} (h : Models M) (a : A) (m n : ℕ) :
    power M a (m+n) = M.add (power M a m) (power M a n) := by
  induction n with
  | zero => simp [power, lawR h]
  | succ n ih =>
    rw [Nat.add_succ, power, ih, lawAssoc h, power]

lemma joinPow {A : Type u} {M : Algebra A} (h : Models M) (a : A) (m n : ℕ)
    (hmn : m ≤ n) : M.sup (power M a m) (power M a n) = power M a n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [powSum h a m k, lawLe h]

lemma powZero {A : Type u} {M : Algebra A} (h : Models M) (n : ℕ) :
    power M M.zero n = M.zero := by
  induction n with
  | zero => rfl
  | succ n ih => rw [power, ih, lawR h]

def generated {A : Type u} {M : Algebra A} (h : Models M) (a : A) :
    Subalgebras M := ⟨Set.range (power M a), by
  refine ⟨⟨0, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨m+n, powSum h a m n⟩
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    rcases le_total m n with hmn | hnm
    · exact ⟨n, (joinPow h a m n hmn).symm⟩
    · exact ⟨m, (lawComm h _ _ ▸ joinPow h a n m hnm).symm⟩
  ⟩

lemma memGenerated {A : Type u} {M : Algebra A} (h : Models M) (a : A) :
    a ∈ (generated h a).val := ⟨1, powOne h a⟩

lemma generatedInj {A : Type u} {M : Algebra A} (h : Models M) :
    Function.Injective (generated h) := by
  intro a b hab
  have ha : a ∈ (generated h b).val := hab ▸ memGenerated h a
  have hb : b ∈ (generated h a).val := hab.symm ▸ memGenerated h b
  obtain ⟨m, hm⟩ := ha
  obtain ⟨n, hn⟩ := hb
  cases m with
  | zero =>
    change M.zero = a at hm
    subst a
    exact (powZero h n).symm.trans hn
  | succ m =>
    cases n with
    | zero =>
      change M.zero = b at hn
      subst b
      exact hm.symm.trans (powZero h (m+1))
    | succ n =>
      have h1 := joinPow h a 1 (n+1) (by omega)
      have h2 := joinPow h b 1 (m+1) (by omega)
      rw [powOne h, hn] at h1
      rw [powOne h, hm] at h2
      exact h2.symm.trans ((lawComm h b a).trans h1)

end OMA.P_mo_499093

open OMA.P_mo_499093

theorem OMA.solution : type_of% @OMA.S_mo_499093.main := by
  constructor
  · intro A M h
    refine ⟨lawAssoc h, ⟨?_, ?_⟩⟩
    · refine ⟨generated h, generatedInj h, fun a => ⟨memGenerated h a, ?_⟩⟩
      intro S ha b hb
      obtain ⟨n, rfl⟩ := hb
      induction n with
      | zero => exact S.property.1
      | succ n ih => exact S.property.2.1 _ ih _ ha
    · rintro ⟨f, hf⟩
      exact ⟨f ∘ generated h, hf.comp (generatedInj h)⟩
  · let M : Algebra ℕ := ⟨0, Nat.add, max⟩
    refine ⟨M, 1, ?_, ?_, ?_⟩
    · intro e he v
      simp [equations] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [Term.eval, M, Nat.add_assoc, max_comm, max_assoc,
        max_eq_right (Nat.le_add_right _ _)]
    · have hp : ∀ n, power M 1 n = n := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => simp [power, M, ih]
      intro m n h
      simpa only [hp] using h
    · apply Set.infinite_range_of_injective
      have hp : ∀ n, power M 1 n = n := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => simp [power, M, ih]
      intro m n h
      simpa only [hp] using h
