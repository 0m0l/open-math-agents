import OMAReductions.R_Erdos949_erdos_949_R3
import Mathlib.SetTheory.Cardinal.Regular

-- A finite collection of dilations versus a single unscaled thinning problem.
-- The first step is the 28-scale midpoint criterion. The second is open.
open Set Cardinal
open scoped Cardinal Pointwise

namespace OMA.R_Erdos949_erdos_949_R3_H3_R1

def H1 : Prop :=
  ∀ S : Set ℝ, (∀ a ∈ S, ∀ b ∈ S, a+b ∉ S) →
    (∀ c : Cardinal.{0}, c < 𝔠 → ∃ T : Set ℝ, c < #T ∧
      ∃ b : Cardinal.{0}, b < 𝔠 ∧ ∀ t ∈ T, ∀ u ∈ T, ∀ p : ℕ,
        (p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 8 ∨ p = 10 ∨ p = 16 ∨ p = 32) →
        ∀ a : ℕ, a ≤ 6 →
          #({z : ℝ | z ∈ S ∧ z + (p:ℝ)*2^a*(t-u) ∈ S ∧
            z + (p:ℝ)*2^a*(t-u)/2 ∉ S} : Set ℝ) ≤ b) →
    ∃ A ⊆ Sᶜ, #A = 𝔠 ∧ A + A ⊆ Sᶜ

-- A restriction at just one scale, at cofinally many cardinalities.
def H2 : Prop :=
  ¬ (𝔠 : Cardinal.{0}).IsRegular →
  ∀ S : Set ℝ, (∀ a ∈ S, ∀ b ∈ S, a+b ∉ S) →
    (∃ H : Submodule ℚ ℝ, #H < 𝔠 ∧ ∀ x : ℝ, ∃ h ∈ H, x+h ∈ S) →
    (∀ d : ℝ, #({z : ℝ | z-d ∈ S ∧ z+d ∈ S ∧ z ∉ S} : Set ℝ) < 𝔠) →
    (∀ k : Cardinal.{0}, ℵ₀ < k → k.IsRegular → k < 𝔠 →
      ∃ B ⊆ Sᶜ, k ≤ #B ∧ B + B ⊆ Sᶜ) →
    (∀ A ⊆ Sᶜ, A + A ⊆ Sᶜ → #A < 𝔠) →
    ∀ c : Cardinal.{0}, c < 𝔠 → ∃ L : Cardinal.{0}, c < L ∧ L ≤ 𝔠 ∧
      ∀ T : Set ℝ, #T = L → ∃ U ⊆ T, #U = L ∧ ∃ b : Cardinal.{0}, b < 𝔠 ∧
        ∀ t ∈ U, ∀ u ∈ U, #({z : ℝ | z ∈ S ∧ z+(t-u) ∈ S ∧ z+(t-u)/2 ∉ S} : Set ℝ) ≤ b

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → OMA.R_Erdos949_erdos_949_R3.H3 := by
  classical
  intro finiteStep singleStep sing S hf cover defects reg
  by_contra no
  have small : ∀ A ⊆ Sᶜ, A + A ⊆ Sᶜ → #A < 𝔠 := by
    intro A ha hp
    exact ((mk_set_le A).trans_eq mk_real).lt_of_ne (fun he => no ⟨A,ha,he,hp⟩)
  apply no
  apply finiteStep S hf
  intro c hc
  obtain ⟨L,hl,hle,thin⟩ := singleStep sing S hf cover defects reg small c hc
  obtain ⟨T,_,ht⟩ := le_mk_iff_exists_subset.mp
    (show L ≤ #(univ : Set ℝ) by simpa [mk_real] using hle)
  let E := fun d : ℝ => {z : ℝ | z ∈ S ∧ z+d ∈ S ∧ z+d/2 ∉ S}
  have retain (n : ℕ) : ∃ U : Set ℝ, #U = L ∧
      ∃ b : Cardinal.{0}, b < 𝔠 ∧ ∀ r : ℕ, 0 < r → r ≤ n →
        ∀ t ∈ U, ∀ u ∈ U, #(E ((r:ℝ)*(t-u))) ≤ b := by
    induction n with
    | zero =>
      refine ⟨T,ht,ℵ₀,aleph0_lt_continuum,?_⟩
      intro r hr he
      exact (hr.not_ge he).elim
    | succ n ih =>
      obtain ⟨U,hu,b,hb,bd⟩ := ih
      have hr : (↑(n+1:ℕ):ℝ) ≠ 0 := by positivity
      let f : ℝ → ℝ := fun x => (↑(n+1:ℕ):ℝ)*x
      have hi : Function.Injective f := fun _ _ he => mul_left_cancel₀ hr he
      obtain ⟨A,ha,ea,k,hk,bd'⟩ := thin (f '' U) ((mk_image_eq hi).trans hu)
      let V := {t ∈ U | f t ∈ A}
      have sub : V ⊆ U := fun _ hx => hx.1
      have onto : A ⊆ f '' V := by
        intro x hx
        obtain ⟨t,ht',rfl⟩ := ha hx
        exact ⟨t,⟨ht',hx⟩,rfl⟩
      have ev : #V = L := le_antisymm ((mk_le_mk_of_subset sub).trans_eq hu)
        (ea.ge.trans ((mk_le_mk_of_subset onto).trans_eq (mk_image_eq hi)))
      refine ⟨V,ev,max b k,max_lt hb hk,?_⟩
      intro s hs hn t htv u huv
      rcases Nat.eq_or_lt_of_le hn with he | he
      · subst s
        rw [mul_sub]
        exact (bd' (f t) htv.2 (f u) huv.2).trans (le_max_right _ _)
      · exact (bd s hs (Nat.le_of_lt_succ he) t htv.1 u huv.1).trans (le_max_left _ _)
  obtain ⟨U,hu,b,hb,bd⟩ := retain (32 * 2^6)
  refine ⟨U,hl.trans_eq hu.symm,b,hb,?_⟩
  intro t ht' u hu' p hp a ha
  have hp0 : 0 < p := by omega
  have hle' : p*2^a ≤ 32*2^6 := Nat.mul_le_mul (by omega)
    (Nat.pow_le_pow_right (by decide) ha)
  have hh := bd (p*2^a) (by positivity) hle' t ht' u hu'
  push_cast at hh
  exact hh

end OMA.R_Erdos949_erdos_949_R3_H3_R1
