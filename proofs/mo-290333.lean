import OMAStatements.S_mo_290333
import Mathlib.Algebra.Polynomial.Degree.Defs

theorem OMA.solution : type_of% @OMA.S_mo_290333.main := by
  intro k _
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rfl
  · intro ⟨a, b⟩
    constructor
    · intro h
      have ha : a = 0 := congrArg Prod.snd h
      subst ha
      exact ⟨(b, 0), rfl⟩
    · rintro ⟨⟨c, e⟩, h⟩
      have ha : a = 0 := (congrArg Prod.fst h).symm
      subst ha
      rfl
  · intro x
    rfl
  · intro ⟨a, b⟩
    constructor
    · intro ha
      dsimp only at ha
      subst ha
      exact ⟨(b, 0), rfl⟩
    · rintro ⟨⟨c, e⟩, h⟩
      exact (congrArg Prod.fst h).symm
  · intro v
    exact ⟨(v, 0), rfl⟩
  · intro ⟨f, hadd, hmul⟩ ⟨a, b⟩
    have h1 := hmul (0, 1) (a, 0)
    have hmul_eq : ((0 : k) * a, (0 : k) * 0 + 1 * a) = (0, a) := by simp
    have hact_eq : (0 : k) * f (a, 0) = 0 := zero_mul _
    rw [hmul_eq, hact_eq] at h1
    exact h1
  · intro p q hpq
    ext n
    have hn := congrArg (fun g => (g n).1 (1, 0)) hpq
    simpa using hn
  · intro hsurj
    let target : ℕ → {f : (k × k) → k //
        (∀ x y : k × k, f (x + y) = f x + f y) ∧
        (∀ r x : k × k, f (r.1 * x.1, r.1 * x.2 + r.2 * x.1) = r.1 * f x)} :=
      fun _ => ⟨fun x => x.1, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
    obtain ⟨p, hp⟩ := hsurj target
    have hdeg := congrArg (fun g => (g (p.support.sup id + 1)).1 (1, 0)) hp
    have hnot : p.support.sup id + 1 ∉ p.support := by
      intro hmem
      have hle : p.support.sup id + 1 ≤ p.support.sup id :=
        Finset.le_sup (f := id) hmem
      omega
    have hcoeff : p.coeff (p.support.sup id + 1) = 0 :=
      Polynomial.notMem_support_iff.mp hnot
    simp [target, hcoeff] at hdeg
