import OMAStatements.S_mo_345913
import Mathlib

open Filter OMA.S_mo_345913

namespace OMA_Helpers

def Large := {f : ℕ → ℕ // ∀ k : ℕ, ∀ᶠ n in atTop, k ≤ f n}

noncomputable def lower (g : Large) (f : ℕ → Large) : Large := by
  refine ⟨fun n => sInf (insert (g.val n)
    (Set.range fun i => max i ((f i).val n - 1))), ?_⟩
  intro k
  have h : ∀ᶠ n in atTop, ∀ i ∈ Set.Iio k, k + 1 ≤ (f i).val n :=
    (eventually_all_finite (Set.finite_Iio k)).2 fun i _ => (f i).property (k + 1)
  filter_upwards [g.property k, h] with n hn hi
  refine le_csInf ⟨_, Set.mem_insert _ _⟩ ?_
  rintro x (rfl | ⟨i, rfl⟩)
  · exact hn
  · by_cases hki : k ≤ i
    · exact le_max_of_le_left hki
    · have := hi i (lt_of_not_ge hki)
      exact le_max_of_le_right (by omega)

theorem lower_le (g : Large) (f : ℕ → Large) (n : ℕ) :
    (lower g f).val n ≤ g.val n :=
  Nat.sInf_le (Set.mem_insert _ _)

theorem lower_lt (g : Large) (f : ℕ → Large) (i : ℕ) :
    ∀ᶠ n in atTop, (lower g f).val n < (f i).val n := by
  filter_upwards [(f i).property (i + 1)] with n hn
  have h : (lower g f).val n ≤ max i ((f i).val n - 1) :=
    Nat.sInf_le (Set.mem_insert_of_mem _ (Set.mem_range_self i))
  omega

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_345913.main := by
  intro I _ _ e he L hL g
  constructor
  · rintro ⟨F, hF, hb⟩ k
    suffices h : ∀ᶠ n in atTop, k ≤ F (e k) n from
      h.mono fun n hn => hn.trans (hb _ _)
    induction k with
    | zero => exact Eventually.of_forall fun _ => Nat.zero_le _
    | succ k ih =>
      filter_upwards [ih, hF _ _ (he (Nat.lt_succ_self k))] with n hn hl
      exact Nat.succ_le_of_lt (lt_of_le_of_lt hn hl)
  · intro hg
    let G : Large := ⟨g, hg⟩
    let step : (b : I) → ((a : I) → a < b → Large) → Large :=
      fun b recs => lower G fun i => if h : L b i < b then recs (L b i) h else G
    let D : I → Large := wellFounded_lt.fix step
    have eqD (b : I) : D b = lower G (fun i =>
        if L b i < b then D (L b i) else G) := by
      unfold D
      rw [WellFounded.fix_eq]
      simp only [step, dite_eq_ite]
    have bound (b : I) (n : ℕ) : (D b).val n ≤ g n := by
      rw [eqD b]
      exact lower_le G _ n
    have dec (b : I) : ∀ a, a < b → ∀ᶠ n in atTop, (D b).val n < (D a).val n := by
      apply wellFounded_lt.induction b
      · intro b ih a hab
        obtain ⟨i, hai, hib⟩ := hL b a hab
        have hl : ∀ᶠ n in atTop, (D b).val n < (D (L b i)).val n := by
          rw [eqD b]
          simpa only [if_pos hib] using
            lower_lt G (fun j => if L b j < b then D (L b j) else G) i
        rcases hai.eq_or_lt with rfl | ha
        · exact hl
        · filter_upwards [hl, ih _ hib a ha] with n hn hm
          exact hn.trans hm
    refine ⟨fun a n => g n - (D a).val n, ?_, fun _ _ => Nat.sub_le _ _⟩
    intro a b hab
    filter_upwards [dec b a hab] with n hn
    have := bound a n
    omega
