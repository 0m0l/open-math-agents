import FormalConjectures.ErdosProblems.«373»
import Mathlib.Data.Nat.Prime.Factorial

namespace OMA.R_Erdos373_erdos_373_variants_maximal_solution_R2

-- Credit: @bigdegenenergy

/-- Neither the factorial index nor its predecessor can be prime in a solution. -/
def H1 : Prop :=
  ∀ (n : ℕ) (l : List ℕ), (n, l) ∈ Erdos373.S →
    ¬Nat.Prime n ∧ ¬Nat.Prime (n - 1)

/-- The open case: above 16, two consecutive composite indices cannot give a solution. -/
def H2 : Prop :=
  ∀ (n : ℕ) (l : List ℕ), 16 < n → ¬Nat.Prime n → ¬Nat.Prime (n - 1) →
    (n, l) ∉ Erdos373.S

private lemma prime_le_of_dvd_factorial_prod {p : ℕ} (hp : Nat.Prime p)
    (l : List ℕ) (hd : p ∣ (l.map Nat.factorial).prod) : ∃ a ∈ l, p ≤ a := by
  induction l with
  | nil => exact (hp.not_dvd_one hd).elim
  | cons a l ih =>
    change p ∣ Nat.factorial a * (l.map Nat.factorial).prod at hd
    rcases hp.dvd_mul.mp hd with ha | hl
    · exact ⟨a, List.mem_cons_self, hp.dvd_factorial.mp ha⟩
    · obtain ⟨b, hb, hpb⟩ := ih hl
      exact ⟨b, List.mem_cons_of_mem _ hb, hpb⟩

/-- A prime in the interval from `n - 1` to `n` would have to occur in some `a!`,
although every factor index `a` is strictly below that interval. -/
lemma prime_case : H1 := by
  intro n l hs
  change Nat.factorial n = (l.map Nat.factorial).prod ∧
    l.Pairwise (· ≥ ·) ∧ l.headI < n - 1 ∧ (∀ a ∈ l, 1 < a) at hs
  obtain ⟨heq, hsorted, hhead, _⟩ := hs
  have exclude (p : ℕ) (hlower : n - 1 ≤ p) (hupper : p ≤ n) : ¬Nat.Prime p := by
    intro hp
    have hd : p ∣ (l.map Nat.factorial).prod := heq ▸ hp.dvd_factorial.mpr hupper
    obtain ⟨a, ha, hpa⟩ := prime_le_of_dvd_factorial_prod hp l hd
    have hah : a ≤ l.headI := by
      cases l with
      | nil => simp at ha
      | cons b t =>
        change a ≤ b
        rcases List.mem_cons.mp ha with rfl | ha
        · exact le_rfl
        · exact (List.pairwise_cons.mp hsorted).1 a ha
    exact (not_le_of_gt (lt_of_le_of_lt hah hhead)) (hlower.trans hpa)
  exact ⟨exclude n (Nat.sub_le n 1) le_rfl, exclude (n - 1) le_rfl (Nat.sub_le n 1)⟩

theorem main : H1 → H2 → type_of% @Erdos373.erdos_373.variants.maximal_solution := by
  intro h1 h2
  constructor
  · change Nat.factorial 16 = ([14, 5, 2].map Nat.factorial).prod ∧
      ([14, 5, 2] : List ℕ).Pairwise (· ≥ ·) ∧
      ([14, 5, 2] : List ℕ).headI < 16 - 1 ∧ (∀ a ∈ ([14, 5, 2] : List ℕ), 1 < a)
    refine ⟨by decide, by decide, by decide, ?_⟩
    simp
  · rintro ⟨n, l⟩ hs
    change n ≤ 16
    by_contra! hlarge
    obtain ⟨hn, hnprev⟩ := h1 n l hs
    exact h2 n l hlarge hn hnprev hs

end OMA.R_Erdos373_erdos_373_variants_maximal_solution_R2
