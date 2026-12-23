import OMAReductions.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2
import Mathlib

/-!
# Uniform refutation along dyadic clause densities

The integer-density statement and the prefix-loss and counting lemmas are due to
@qma951654-ctrl (PR 172084). The separate rational-prefix construction is due
to @chenran818 (PR 181759). Here a single transformed program must work at
every larger dyadic density. At density 2^k it may leave n/k clauses unsatisfied.
Consequently the remaining hardness hypothesis excludes one program working
at every sufficiently large level k. The two hypotheses are independent.
-/

namespace OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H2_R2

open OMA.S_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form
open OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2
open Finset

private theorem le_dyadic (k : ℕ) : k ≤ 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have pos : 0 < (2:ℕ)^k := by positivity
    rw [pow_succ]
    omega

private theorem source_soundness {d n s : ℕ} (hd : 0 < d) (hs : s ≤ d*n)
    (loss : d*(d*n-s) ≤ n) :
    (1-1/(d:ℚ)^2)*((d*n:ℕ):ℚ) ≤ (s:ℚ) := by
  have pos : 0 < (d:ℚ) := by exact_mod_cast hd
  have rat : (((d*(d*n-s):ℕ):ℚ)) ≤ (n:ℚ) := by exact_mod_cast loss
  rw [Nat.cast_mul, Nat.cast_sub hs] at rat
  have err : ((d*n:ℕ):ℚ) - (s:ℚ) ≤ (n:ℚ) / (d:ℚ) :=
    (le_div_iff₀ pos).2 (by simpa only [mul_comm] using rat)
  have threshold : (1-1/(d:ℚ)^2)*((d*n:ℕ):ℚ) = ((d*n:ℕ):ℚ) - (n:ℚ)/(d:ℚ) := by
    rw [Nat.cast_mul]
    field_simp [pos.ne']
  rw [threshold]
  linarith

/-- A single program for the fixed source density and test works across every larger dyadic density. -/
def H1 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ f : List Bool → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (fun b : Bool => [b]) f) →
    ∃ g : List Bool → Bool,
      Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (fun b : Bool => [b]) g) ∧
      ∀ (k : ℕ) (hd : d ≤ 2^k) (n : ℕ) (I : Fin (2^k*n) → Fin 3 → Fin n × Bool),
        g (encInst I) = f (encInst (fun j : Fin (d*n) => I (Fin.castLE (Nat.mul_le_mul_right n hd) j)))

/-- A uniform tester cannot meet both conditions on all sufficiently large dyadic levels.
The soundness promise at level k is an integer bound on the number of violated clauses. -/
def H2 : Prop :=
  ¬ ∃ g : List Bool → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (fun b : Bool => [b]) g) ∧
    ∀ᶠ k : ℕ in Filter.atTop,
      (∀ (n : ℕ) (I : Fin (2^k*n) → Fin 3 → Fin n × Bool),
        (∃ a : Fin n → Bool, k*(2^k*n-numSat I a) ≤ n) → g (encInst I) = false) ∧
      (∀ᶠ n : ℕ in Filter.atTop, (1/2 : ℚ)*(Fintype.card (Fin (2^k*n) → Fin 3 → Fin n × Bool) : ℚ) ≤
        ((univ.filter (fun I : Fin (2^k*n) → Fin 3 → Fin n × Bool => g (encInst I) = true)).card : ℚ))

theorem main : H1 → H2 → OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2.H2 := by
  classical
  intro crop hard d hd
  rintro ⟨f,pf,sound,prob⟩
  obtain ⟨g,pg,agree⟩ := crop d hd f pf
  apply hard
  refine ⟨g,pg,?_⟩
  filter_upwards [Filter.eventually_ge_atTop d] with k hk
  have hD : d ≤ 2^k := hk.trans (le_dyadic k)
  constructor
  · intro n I good
    obtain ⟨a,ha⟩ := good
    let le := Nat.mul_le_mul_right n hD
    let J := fun j : Fin (d*n) => I (Fin.castLE le j)
    rw [agree k hD n I]
    apply sound
    refine ⟨a,?_⟩
    have inside : d*n-numSat J a ≤ 2^k*n-numSat I a := unsatisfied_prefix le I a
    have lim : d*(d*n-numSat J a) ≤ n := (Nat.mul_le_mul hk inside).trans ha
    have size : numSat J a ≤ d*n := (Finset.card_filter_le _ _).trans_eq (by simp)
    exact source_soundness (by omega) size lim
  · filter_upwards [prob] with n hn
    let m := d*n
    let M := 2^k*n
    let le : m ≤ M := Nat.mul_le_mul_right n hD
    let C := Fin 3 → Fin n × Bool
    let P := fun J : Fin m → C => f (encInst J)
    have eq : ∀ I : Fin M → C, g (encInst I) = P (fun j => I (Fin.castLE le j)) :=
      fun I => agree k hD n I
    simp_rw [eq]
    rw [prefix_count m M le P]
    have card : Fintype.card (Fin M → C) =
        Fintype.card (Fin m → C) * Fintype.card (Fin (M-m) → C) := by
      simp only [Fintype.card_fun,Fintype.card_fin,← pow_add,Nat.add_sub_of_le le]
    change (1/2:ℚ)*(Fintype.card (Fin M → C):ℚ) ≤ _
    rw [card,Nat.cast_mul,Nat.cast_mul]
    change (1/2:ℚ)*(Fintype.card (Fin m → C):ℚ) ≤
      ((univ.filter (fun J => P J=true)).card:ℚ) at hn
    linarith only [mul_le_mul_of_nonneg_right hn (show (0:ℚ) ≤ Fintype.card (Fin (M-m) → C) by positivity)]

end OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H2_R2
