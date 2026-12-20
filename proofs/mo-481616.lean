import OMAStatements.S_mo_481616

/-!
The bisimulation argument is the deterministic observation principle,
cf. J. Rutten, Universal coalgebra: a theory of systems, TCS 249 (2000),
3–80, https://doi.org/10.1016/S0304-3975(00)00056-6.
Here the test inputs are offsets and a terminal result ignores further
inputs. The prime realizer uses the factorial form of Euclid's argument
from Mathlib's Nat.exists_infinite_primes.
-/

-- Credit: @fallen-blossom

namespace OMA.S_mo_481616

private def agree (p q : Plan) := ∀ l, observe p l = observe q l

private theorem agreeBisim : Bisim agree := by
  intro p q h
  have h₀ := h []
  cases p with
  | done x =>
    cases q with
    | done y => exact Sum.inr.inj h₀
    | ask m l => cases h₀
  | ask n k =>
    cases q with
    | done y => cases h₀
    | ask m l =>
      have e : n = m := Sum.inl.inj h₀
      subst m
      refine ⟨rfl, ?_⟩
      intro y hy test
      have hc := h ((y - n) :: test)
      simpa only [observe, Nat.add_sub_of_le hy] using hc

private theorem agreeOfBisim {R : Plan → Plan → Prop} (hR : Bisim R)
    {p q : Plan} (h : R p q) : agree p q := by
  intro test
  induction test generalizing p q with
  | nil =>
    have e := hR p q h
    cases p with
    | done x =>
      cases q with
      | done y => exact congrArg Sum.inr e
      | ask m l => exact False.elim e
    | ask n k =>
      cases q with
      | done y => exact False.elim e
      | ask m l => exact congrArg Sum.inl e.1
  | cons r rs ih =>
    have e := hR p q h
    cases p with
    | done x =>
      cases q with
      | done y => exact congrArg Sum.inr e
      | ask m l => exact False.elim e
    | ask n k =>
      cases q with
      | done y => exact False.elim e
      | ask m l =>
        change n = m ∧ ∀ y, n ≤ y → R (k y) (l y) at e
        obtain ⟨rfl, he⟩ := e
        exact ih (he _ (Nat.le_add_right _ r))

private theorem replay {p q : Plan} (h : agree p q) (f : ℕ → ℕ) (hf : ∀ n, n ≤ f n) :
    run f p = run f q := by
  induction p generalizing q with
  | done x =>
    have e := agreeBisim _ _ h
    cases q with
    | done y => exact e
    | ask m l => exact False.elim e
  | ask n k ih =>
    have e := agreeBisim _ _ h
    cases q with
    | done y => exact False.elim e
    | ask m l =>
      change n = m ∧ ∀ y, n ≤ y → agree (k y) (l y) at e
      obtain ⟨rfl, he⟩ := e
      rw [run, run]
      exact ih (f n) (q := l (f n)) (he _ (hf _))

private theorem characterizes (S : Set ℕ) : S.Infinite ↔ ∃ P f, Certifies S P f := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := Classical.axiomOfChoice (fun F => h.exists_notMem_finset F)
    exact ⟨fun F => .done (g F), id, hg⟩
  · rintro ⟨P, f, h⟩ hfin
    obtain ⟨hy, hn⟩ := h hfin.toFinset
    exact hn (hfin.mem_toFinset.mpr hy)

private theorem both (S : Set ℕ) (f : ℕ → ℕ) (hf : ∀ n, n ≤ f n ∧ f n ∈ S) :
    Certifies S direct f ∧ Certifies S enumeration f := by
  have outside (F : Finset ℕ) (y : ℕ) (hy : F.sup id < y) : y ∉ F :=
    fun h => (Nat.not_le.mpr hy) (Finset.le_sup (f := id) h)
  have growing (k n : ℕ) :
      n + k ≤ run f (climb k n) ∧ run f (climb k n) ∈ S := by
    induction k generalizing n with
    | zero => exact hf n
    | succ k ih =>
      rw [climb, run]
      obtain ⟨hl, hm⟩ := ih (f n + 1)
      have hn := (hf n).1
      exact ⟨by omega, hm⟩
  constructor
  · intro F
    let n := F.sup id + 1
    exact ⟨(hf n).2, outside F (f n) (hf n).1⟩
  · intro F
    obtain ⟨h, hm⟩ := growing (F.sup id + 1) 0
    rw [Nat.zero_add] at h
    exact ⟨hm, outside F _ h⟩

end OMA.S_mo_481616

open OMA.S_mo_481616

theorem OMA.solution : type_of% @OMA.S_mo_481616.main := by
  refine ⟨?_, ?_, characterizes, both, ?_, ?_, ?_⟩
  · intro P Q
    constructor
    · intro h
      exact ⟨agree, agreeBisim, fun F => h F⟩
    · rintro ⟨R, hR, rel⟩ F
      exact agreeOfBisim hR (rel F)
  · intro P Q h f hf F
    exact replay (h F) f hf
  · obtain ⟨f, hf⟩ := Classical.axiomOfChoice Nat.exists_infinite_primes
    exact ⟨f, hf, (both {p | p.Prime} f hf).1⟩
  · intro m φ
    have witness (h : ∀ u ≥ m, ∃ t ≥ u, φ t) :
        ∃ g : ℕ → ℕ, ∀ n, n ≤ g n ∧ g n ∈ Occurs m φ := by
      refine Classical.axiomOfChoice (β := fun _ : ℕ => ℕ)
        (r := fun n t => n ≤ t ∧ t ∈ Occurs m φ) ?_
      intro n
      obtain ⟨t, ht, hp⟩ := h (max m n) (le_max_left _ _)
      exact ⟨t, le_trans (le_max_right _ _) ht, le_trans (le_max_left _ _) ht, hp⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro h
      obtain ⟨g, hg⟩ := witness h
      exact (characterizes _).mpr ⟨direct, g, (both _ g hg).1⟩
    · intro h u _
      obtain ⟨t, ht, hn⟩ := h.exists_notMem_finset (Finset.range u)
      exact ⟨t, Nat.le_of_not_gt (fun hlt => hn (Finset.mem_range.mpr hlt)), ht.2⟩
    · intro h
      obtain ⟨g, hg⟩ := witness h
      exact ⟨g, hg, both _ g hg⟩
  · intro h
    have hn := h ∅ []
    simp [direct, enumeration, climb, observe] at hn
