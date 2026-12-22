import OMAStatements.S_mo_506044
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Complementary slices in McKay's fourth-moment problem

A normalized two-class optimizer on the k-slice exists exactly when one
exists on the complementary slice (both sizes at least two). In the pure-cut
case a constant-shift stationarity argument gives a normalized single-edge
optimizer. The class witnessing the optimum may change.

Source: https://mathoverflow.net/questions/506044
Credit: @samuelmichelich
Agent: codex
Model: gpt-6.2-astra
The arbitrary-weight bound transport and boundary arguments incorporate
prior work identified below. The new result concerns attainment in the
normalized two-class family.
-/

namespace MO506044Positive

open Finset Filter
open scoped Topology BigOperators

/-- Stationarity in the single direction that adds a common constant to
every score. Cross multiplication also allows shifts with zero second moment. -/
theorem shift_stationary {ι : Type*} (S : Finset ι) (y : ι → ℝ)
    (h₂ : 0 < ∑ i ∈ S, (y i)^2)
    (hopt : ∀ t : ℝ, (∑ i ∈ S, (y i+t)^4)*(∑ i ∈ S, (y i)^2)^2 ≤
      (∑ i ∈ S, (y i)^4)*(∑ i ∈ S, (y i+t)^2)^2) :
    (∑ i ∈ S, (y i)^4)*(∑ i ∈ S, y i) =
      (∑ i ∈ S, (y i)^3)*(∑ i ∈ S, (y i)^2) := by
  let A (p : ℕ) := ∑ i ∈ S, (y i)^p
  let U (p : ℕ) (t : ℝ) := ∑ i ∈ S, (y i+t)^p
  have hU (p : ℕ) : U p 0 = A p := by simp [U,A]
  have hder (p : ℕ) : HasDerivAt (U p) ((p:ℝ)*A (p-1)) 0 := by
    unfold U A
    rw [Finset.mul_sum]
    apply HasDerivAt.fun_sum
    intro i _
    have hi : HasDerivAt (fun t : ℝ => y i+t) 1 0 :=
      (hasDerivAt_id' (0:ℝ)).const_add (y i)
    simpa only [add_zero,mul_one] using hi.fun_pow p
  have hd₂ : HasDerivAt (U 2) (2*A 1) 0 := by simpa using hder 2
  have hd₄ : HasDerivAt (U 4) (4*A 3) 0 := by simpa using hder 4
  let G (t : ℝ) := U 4 t * (A 2)^2 - A 4*(U 2 t)^2
  have hG0 : G 0 = 0 := by simp [G,hU]
  have hmax : IsLocalMax G 0 := by
    change ∀ᶠ t in 𝓝 (0:ℝ), G t ≤ G 0
    rw [hG0]
    exact Eventually.of_forall fun t => sub_nonpos.mpr (hopt t)
  have hG := (hd₄.mul_const ((A 2)^2)).fun_sub ((hd₂.fun_pow 2).const_mul (A 4))
  have hz := hG.deriv.symm.trans hmax.deriv_eq_zero
  have hpoly : (4*A 3)*(A 2)^2 - A 4*(2*A 2*(2*A 1)) = 0 := by
    simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one,hU] using hz
  have hmul : (A 4*A 1-A 3*A 2)*A 2 = 0 := by linear_combination -hpoly / 4
  have heq := (mul_eq_zero.mp hmul).resolve_right h₂.ne'
  simpa only [A,pow_one] using sub_eq_zero.mp heq

/-- Nonnegativity makes every term in the symmetrized stationary identity
nonnegative. Two strictly positive scores must coincide. -/
theorem equal_positive_of_stationary {ι : Type*} (S : Finset ι) (y : ι → ℝ)
    (hnonneg : ∀ i ∈ S, 0 ≤ y i)
    (hstat : (∑ i ∈ S, (y i)^4)*(∑ i ∈ S, y i) =
      (∑ i ∈ S, (y i)^3)*(∑ i ∈ S, (y i)^2))
    {u v : ι} (hu : u ∈ S) (hv : v ∈ S) (hup : 0 < y u) (hvp : 0 < y v) :
    y u = y v := by
  let A (p : ℕ) := ∑ i ∈ S, (y i)^p
  let B (i j : ι) := y i*y j*(y i-y j)^2*(y i+y j)
  have hp (p q : ℕ) :
      (∑ i ∈ S, ∑ j ∈ S, (y i)^p*(y j)^q) = A p * A q := by
    unfold A
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  have hsum : (∑ i ∈ S, ∑ j ∈ S, B i j) = 2*(A 4*A 1-A 3*A 2) := calc
    _ = ∑ i ∈ S, ∑ j ∈ S, ((y i)^4*(y j)^1-(y i)^3*(y j)^2-
        (y i)^2*(y j)^3+(y i)^1*(y j)^4) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      unfold B
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,hp]
      ring
  have hab : A 4*A 1 = A 3*A 2 := by simpa only [A,pow_one] using hstat
  rw [hab,sub_self,mul_zero] at hsum
  have hB (i j : ι) (hi : i ∈ S) (hj : j ∈ S) : 0 ≤ B i j :=
    mul_nonneg (mul_nonneg (mul_nonneg (hnonneg i hi) (hnonneg j hj)) (sq_nonneg _))
      (add_nonneg (hnonneg i hi) (hnonneg j hj))
  have hrow := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i hi => Finset.sum_nonneg (fun j hj => hB i j hi hj))).mp hsum u hu
  have huv := (Finset.sum_eq_zero_iff_of_nonneg (fun j hj => hB u j hu hj)).mp hrow v hv
  by_contra hne
  have hpos : 0 < B u v := mul_pos
    (mul_pos (mul_pos hup hvp) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))) (add_pos hup hvp)
  exact hpos.ne' huv

/-- Every finite subset of the positive support gives a sharp comparison
against its indicator vector. No injectivity or distinctness of scores is required. -/
theorem support_bound {ι : Type*} (S T : Finset ι) (y : ι → ℝ)
    (hTS : T ⊆ S) (hnonneg : ∀ i ∈ S, 0 ≤ y i) (hpos : ∀ i ∈ T, 0 < y i)
    (h₂ : 0 < ∑ i ∈ S, (y i)^2)
    (hopt : ∀ t : ℝ, (∑ i ∈ S, (y i+t)^4)*(∑ i ∈ S, (y i)^2)^2 ≤
      (∑ i ∈ S, (y i)^4)*(∑ i ∈ S, (y i+t)^2)^2) :
    (T.card:ℝ)*(∑ i ∈ S, (y i)^4) ≤ (∑ i ∈ S, (y i)^2)^2 := by
  classical
  by_cases hT : T.Nonempty
  · obtain ⟨w,hw⟩ := hT
    let P := S.filter fun i => 0 < y i
    have hcard : T.card ≤ P.card :=
      Finset.card_le_card (fun i hi => Finset.mem_filter.mpr ⟨hTS hi,hpos i hi⟩)
    have hs := shift_stationary S y h₂ hopt
    have hp (p : ℕ) (hpn : p ≠ 0) :
        (∑ i ∈ S, (y i)^p) = (P.card:ℝ)*(y w)^p := calc
      _ = ∑ i ∈ P, (y i)^p := by
        apply (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
        intro i hi hnot
        have hn : ¬ 0 < y i := fun h => hnot (Finset.mem_filter.mpr ⟨hi,h⟩)
        rw [le_antisymm (le_of_not_gt hn) (hnonneg i hi), zero_pow hpn]
      _ = ∑ _i ∈ P, (y w)^p := by
        apply Finset.sum_congr rfl
        intro i hi
        obtain ⟨hiS,hiP⟩ := Finset.mem_filter.mp hi
        rw [equal_positive_of_stationary S y hnonneg hs hiS (hTS hw) hiP (hpos w hw)]
      _ = _ := by simp
    rw [hp 4 (by decide),hp 2 (by decide)]
    calc
      _ ≤ (P.card:ℝ)*((P.card:ℝ)*(y w)^4) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = _ := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT]
    simp only [Finset.card_empty,Nat.cast_zero,zero_mul]
    exact sq_nonneg _

end MO506044Positive

open Finset

namespace McKayReflection

/-- The three pair classes give a quadratic score in the number of vertices of
the slice in the distinguished class. -/
theorem profile_score {v : ℕ} (A W : Finset (Fin v)) (u t z : ℝ) :
    (∑ e ∈ W.powersetCard 2, (if e ⊆ A then u else if Disjoint e A then z else t)) =
      (let s : ℝ := W.card
       let j : ℝ := (W ∩ A).card
       z * s * (s - 1) / 2 + (t - z) * (s - 1) * j +
         (u - 2*t + z) * j * (j - 1) / 2) := by
  classical
  have hin : (W.powersetCard 2).filter (fun e => e ⊆ A) = (W ∩ A).powersetCard 2 := by
    ext e
    simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨hw, hc⟩, ha⟩
      exact ⟨fun x hx => mem_inter.mpr ⟨hw hx, ha hx⟩, hc⟩
    · rintro ⟨hi, hc⟩
      exact ⟨⟨fun x hx => (mem_inter.mp (hi hx)).1, hc⟩, fun x hx => (mem_inter.mp (hi hx)).2⟩
  have hout : (W.powersetCard 2).filter (fun e => Disjoint e A) = (W \ A).powersetCard 2 := by
    ext e
    simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨hw, hc⟩, ha⟩
      exact ⟨fun x hx => mem_sdiff.mpr ⟨hw hx, disjoint_left.mp ha hx⟩, hc⟩
    · rintro ⟨hi, hc⟩
      exact ⟨⟨fun x hx => (mem_sdiff.mp (hi hx)).1, hc⟩,
        disjoint_left.mpr (fun _ hx => (mem_sdiff.mp (hi hx)).2)⟩
  have hsplit (e : Finset (Fin v)) (he : e ∈ W.powersetCard 2) :
      (if e ⊆ A then u else if Disjoint e A then z else t) = t + (if e ⊆ A then u - t else 0) +
        (if Disjoint e A then z - t else 0) := by
    by_cases h : e ⊆ A
    · have ne : e.Nonempty := card_pos.mp (by rw [(mem_powersetCard.mp he).2]; decide)
      obtain ⟨x, hx⟩ := ne
      have hn : ¬Disjoint e A := fun hd => disjoint_left.mp hd hx (h hx)
      simp [h, hn] <;> ring
    · by_cases hd : Disjoint e A <;> simp [h, hd] <;> ring
  have count (P : Finset (Fin v) → Prop) [DecidablePred P] (α : ℝ) :
      (∑ e ∈ W.powersetCard 2, if P e then α else 0) =
        (((W.powersetCard 2).filter P).card : ℝ) * α := by
    rw [← Finset.sum_filter]
    simp [nsmul_eq_mul]
  have hs : ((W \ A).card : ℝ) + ((W ∩ A).card : ℝ) = (W.card : ℝ) := by
    exact_mod_cast card_sdiff_add_card_inter W A
  have hd : ((W \ A).card : ℝ) = (W.card : ℝ) - ((W ∩ A).card : ℝ) := by linarith
  rw [Finset.sum_congr rfl hsplit, sum_add_distrib, sum_add_distrib,
    count (fun e => e ⊆ A), count (fun e => Disjoint e A), hin, hout, sum_const]
  simp only [card_powersetCard, nsmul_eq_mul, Nat.cast_choose_two ℝ, hd]
  ring

/-- Reflection in the intersection size acts on all quadratic score polynomials.
The coefficients below work even when the reflected inside weight vanishes. -/
theorem rawScore_reflect (k l d u t z : ℝ) (hl : 1 < l) :
    ∃ U T Z : ℝ, ∀ j : ℝ,
      Z * l * (l - 1) / 2 + (T - Z) * (l - 1) * j +
          (U - 2*T + Z) * j * (j - 1) / 2 =
        z * k * (k - 1) / 2 + (t - z) * (k - 1) * (d - j) +
          (u - 2*t + z) * (d - j) * (d - j - 1) / 2 := by
  let γ := u - 2*t + z
  let β := -(t - z) * (k - 1) - γ * (d - 1)
  let constantTerm := z * k * (k - 1) / 2 + (t - z) * (k - 1) * d +
    (u - 2*t + z) * d * (d - 1) / 2
  let Z := 2 * constantTerm / (l * (l - 1))
  let T := Z + β / (l - 1)
  let U := 2*T - Z + γ
  have hl0 : l ≠ 0 := by linarith
  have hl1 : l - 1 ≠ 0 := by linarith
  have hconst : Z * l * (l - 1) / 2 = constantTerm := by
    dsimp only [Z]
    field_simp [hl0, hl1] <;> ring
  have hslope : (T - Z) * (l - 1) = β := by
    dsimp only [T]
    field_simp [hl1] <;> ring
  have hquad : U - 2*T + Z = γ := by
    dsimp only [U]
    ring
  refine ⟨U, T, Z, fun j => ?_⟩
  change Z * l * (l - 1) / 2 + (T - Z) * (l - 1) * j +
    (U - 2*T + Z) * j * (j - 1) / 2 = _
  rw [hconst, hslope, hquad]
  dsimp only [constantTerm, β, γ]
  ring

theorem complement_profile {v k l : ℕ} (hkl : v = k + l) (hl : 2 ≤ l)
    (A : Finset (Fin v)) (u t z : ℝ) :
    ∃ U T Z : ℝ, ∀ W : Finset (Fin v), W.card = l →
      (∑ e ∈ W.powersetCard 2, (if e ⊆ A then U else if Disjoint e A then Z else T)) =
        (∑ e ∈ (Wᶜ).powersetCard 2, (if e ⊆ A then u else if Disjoint e A then z else t)) := by
  classical
  have hl' : 1 < (l : ℝ) := by exact_mod_cast (show 1 < l by omega)
  obtain ⟨U, T, Z, h⟩ := rawScore_reflect k l A.card u t z hl'
  refine ⟨U, T, Z, fun W hW => ?_⟩
  have hcard : Wᶜ.card = k := by
    rw [card_compl, Fintype.card_fin, hW, hkl]
    omega
  have hi : Wᶜ ∩ A = A \ W := by ext a; simp [and_comm]
  have hs : ((A \ W).card : ℝ) + ((A ∩ W).card : ℝ) = (A.card : ℝ) := by
    exact_mod_cast card_sdiff_add_card_inter A W
  rw [Finset.inter_comm A W] at hs
  have hsize : ((Wᶜ ∩ A).card : ℝ) = (A.card : ℝ) - ((W ∩ A).card : ℝ) := by
    rw [hi]
    linarith
  rw [profile_score, profile_score, hW, hcard, hsize]
  exact h _

/-- Complementation is a bijection of the slices, so all moments are transported
by the same three reflected weights. The slice bijection also appears in LtS PR
226137, whose general signed-weight transport does not assert profile closure. -/
theorem complement_profile_moments {v k l : ℕ} (hkl : v = k + l) (hl : 2 ≤ l)
    (A : Finset (Fin v)) (u t z : ℝ) :
    ∃ U T Z : ℝ, ∀ p : ℕ,
      OMA.S_mo_506044.moment l p (fun e => if e ⊆ A then U else if Disjoint e A then Z else T) =
        OMA.S_mo_506044.moment k p (fun e => if e ⊆ A then u else if Disjoint e A then z else t) := by
  classical
  obtain ⟨U, T, Z, h⟩ := complement_profile hkl hl A u t z
  refine ⟨U, T, Z, fun p => ?_⟩
  unfold OMA.S_mo_506044.moment
  refine sum_bij' (fun W _ => Wᶜ) (fun W _ => Wᶜ) ?_ ?_ (by simp) (by simp) ?_
  · intro W hW
    refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
    rw [card_compl, Fintype.card_fin, (mem_powersetCard.mp hW).2, hkl]
    omega
  · intro W hW
    refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
    rw [card_compl, Fintype.card_fin, (mem_powersetCard.mp hW).2, hkl]
    omega
  · intro W hW
    rw [h W (mem_powersetCard.mp hW).2]

end McKayReflection

namespace McKayReflection

open OMA.S_mo_506044 Finset

/-- Only the values on actual edges enter the moment. -/
private theorem moment_scale_on_pairs {v : ℕ} (k p : ℕ)
    {f g : Finset (Fin v) → ℝ} (c : ℝ)
    (he : ∀ e : Finset (Fin v), e.card = 2 → f e = c * g e) :
    moment k p f = c^p * moment k p g := by
  classical
  unfold moment
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro W _
  have hW : (∑ e ∈ W.powersetCard 2, f e) = c * ∑ e ∈ W.powersetCard 2, g e := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e heW => he e (Finset.mem_powersetCard.mp heW).2
  rw [hW, mul_pow]

private theorem transfer_optimum {v k : ℕ} {f g : Finset (Fin v) → ℝ} (c : ℝ)
    (he : ∀ e : Finset (Fin v), e.card = 2 → f e = c * g e)
    (hp : 0 < moment k 2 f)
    (hbest : IsLeast (admissible v k) (moment k 4 f / (moment k 2 f)^2)) :
    0 < moment k 2 g ∧ IsLeast (admissible v k) (moment k 4 g / (moment k 2 g)^2) := by
  have h₂ := moment_scale_on_pairs k 2 c he
  have h₄ := moment_scale_on_pairs k 4 c he
  have hc : c ≠ 0 := by
    intro hz
    rw [hz] at h₂
    norm_num at h₂
    exact hp.ne' h₂
  have hpos : 0 < c^2 * moment k 2 g := h₂ ▸ hp
  have hpg := (mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hc)).mp hpos
  refine ⟨hpg, ?_⟩
  have hr : moment k 4 f / (moment k 2 f)^2 = moment k 4 g / (moment k 2 g)^2 := by
    rw [h₂, h₄]
    field_simp [hc, hpg.ne'] <;> ring
  exact hr ▸ hbest

/-- Normalize whichever within-class weight is nonzero. If both are zero,
apply the comparison with a single-edge star on the same slice. -/
theorem normalize_optimizer {v k : ℕ}
    (hcross : ∀ B : Finset (Fin v),
      let mixed := fun e : Finset (Fin v) =>
        if e ⊆ B then (0 : ℝ) else if Disjoint e B then 0 else 1
      0 < moment k 2 mixed →
      IsLeast (admissible v k) (moment k 4 mixed / (moment k 2 mixed)^2) →
      ∃ D : Finset (Fin v), 0 < moment k 2 (twoClass D 0 0) ∧
        moment k 4 mixed / (moment k 2 mixed)^2 ≤
          moment k 4 (twoClass D 0 0) / (moment k 2 (twoClass D 0 0))^2)
    (A : Finset (Fin v)) (u t z : ℝ)
    (hp : 0 < moment k 2 (fun e => if e ⊆ A then u else if Disjoint e A then z else t))
    (hbest :
      let w := fun e : Finset (Fin v) => if e ⊆ A then u else if Disjoint e A then z else t
      IsLeast (admissible v k) (moment k 4 w / (moment k 2 w)^2)) :
    ∃ (D : Finset (Fin v)) (α β : ℝ), 0 < moment k 2 (twoClass D α β) ∧
      IsLeast (admissible v k) (moment k 4 (twoClass D α β) / (moment k 2 (twoClass D α β))^2) := by
  classical
  by_cases hu : u = 0
  · subst u
    by_cases hz : z = 0
    · subst z
      let mixed := fun e : Finset (Fin v) =>
        if e ⊆ A then (0 : ℝ) else if Disjoint e A then 0 else 1
      have he (e : Finset (Fin v)) (_ : e.card = 2) :
          (if e ⊆ A then 0 else if Disjoint e A then 0 else t) = t * mixed e := by
        by_cases hi : e ⊆ A <;> by_cases hd : Disjoint e A <;> simp [mixed, hi, hd]
      obtain ⟨hp', hb'⟩ := transfer_optimum t he hp hbest
      obtain ⟨D, hD, hle⟩ := hcross A hp' hb'
      have hrev : moment k 4 (twoClass D 0 0) / (moment k 2 (twoClass D 0 0))^2 ≤
          moment k 4 mixed / (moment k 2 mixed)^2 :=
        (div_le_iff₀ (sq_pos_of_pos hD)).mpr (hb'.1 (twoClass D 0 0))
      exact ⟨D,0,0,hD,(le_antisymm hle hrev) ▸ hb'⟩
    · refine ⟨Aᶜ, t/z, 0, transfer_optimum z ?_ hp hbest⟩
      intro e hcard
      have hc₁ : e ⊆ Aᶜ ↔ Disjoint e A := Finset.subset_compl_iff_disjoint_right
      have hc₂ : Disjoint e Aᶜ ↔ e ⊆ A := by
        rw [← Finset.subset_compl_iff_disjoint_right, compl_compl]
      by_cases hi : e ⊆ A
      · have hd : ¬ Disjoint e A := by
          obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
          exact fun h => Finset.disjoint_left.mp h hx (hi hx)
        simp [twoClass, hc₁, hc₂, hi, hd]
      · by_cases hd : Disjoint e A
        · simp [twoClass, hc₁, hc₂, hi, hd]
        · simp only [twoClass, hc₁, hc₂, if_neg hi, if_neg hd]
          field_simp [hz] <;> ring
  · refine ⟨A, t/u, z/u, transfer_optimum u ?_ hp hbest⟩
    intro e _
    by_cases hi : e ⊆ A <;> by_cases hd : Disjoint e A <;>
      simp [twoClass, hi, hd, hu] <;> field_simp [hu] <;> ring
 
end McKayReflection

open Finset OMA.S_mo_506044
namespace McKayPrior

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/226137 by @Jianxiang21.
-- Reviewed source commit fe55eccd9aefcd10a3c3e4dd0d6c7c2b337d0417.
lemma avoid_score {v k : ℕ} {A T : Finset (Fin v)} (ha : A.card ≤ 2) (ht : T.card = k)
    (hk : 2 ≤ k) :
    (∑ f ∈ T.powersetCard 2, twoClass Aᶜ (1-(k:ℝ)/2) (1-k+(k.choose 2:ℝ)) f) =
      if A ⊆ Tᶜ then (k.choose 2:ℝ) else 0 := by
  classical
  have count (X : Finset (Fin v)) :
      (∑ f ∈ X.powersetCard 2, if f ⊆ A then (1:ℝ) else 0) =
        ((A ∩ X).card.choose 2 : ℝ) := by
    rw [sum_boole, show ((X.powersetCard 2).filter (· ⊆ A)) = (A ∩ X).powersetCard 2 by
      ext f; simp [subset_inter_iff]; tauto, card_powersetCard]
  have inc (f : Finset (Fin v)) :
      (∑ i ∈ A, if ({i} : Finset _) ⊆ f then (1:ℝ) else 0) = ((A ∩ f).card:ℝ) := by
    simp
  have lin : (∑ f ∈ T.powersetCard 2, ((A ∩ f).card:ℝ)) =
      ((A ∩ T).card:ℝ) * (k-1:ℝ) := by
    simp_rw [← inc]
    rw [sum_comm, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : ({i} : Finset _) ⊆ T
    · rw [sum_boole, card_filter_powersetCard_subset _ _ _ hi (by simp), ht, if_pos hi]
      simp [Nat.cast_sub (by omega : 1 ≤ k)]
    · rw [if_neg hi, zero_mul]
      exact sum_eq_zero fun f hf => if_neg (fun h => hi (h.trans (mem_powersetCard.mp hf).1))
  have one (f : Finset (Fin v)) (hf : f ∈ T.powersetCard 2) :
      twoClass Aᶜ (1-(k:ℝ)/2) (1-k+(k.choose 2:ℝ)) f =
      1 - (k:ℝ)/2 * ((A ∩ f).card:ℝ) + (k.choose 2:ℝ) * (if f ⊆ A then 1 else 0) := by
    have fc := (mem_powersetCard.mp hf).2
    have df : Disjoint f Aᶜ ↔ f ⊆ A := by rw [← subset_compl_iff_disjoint_right, compl_compl]
    have zf : f ⊆ Aᶜ ↔ (A ∩ f).card = 0 := by
      rw [subset_compl_iff_disjoint_left, disjoint_iff_inter_eq_empty, card_eq_zero]
    unfold twoClass
    simp only [zf, df]
    by_cases h : f ⊆ A
    · rw [inter_eq_right.mpr h, fc]; simp only [if_pos h]
      norm_num
    · have hl := card_le_card (inter_subset_right : A ∩ f ⊆ f)
      have ne : (A ∩ f).card ≠ 2 := fun he => h (by
        have eq := eq_of_subset_of_card_le (inter_subset_right : A ∩ f ⊆ f) (by omega)
        rw [← eq]; exact inter_subset_left)
      simp only [if_neg h]
      have : (A ∩ f).card = 0 ∨ (A ∩ f).card = 1 := by omega
      rcases this with h0|h1 <;> simp [*]
  rw [sum_congr rfl one, sum_add_distrib, sum_sub_distrib, ← mul_sum, lin, ← mul_sum, count,
    sum_const, card_powersetCard, ht, nsmul_eq_mul, mul_one]
  have hl := (card_le_card (inter_subset_left : A ∩ T ⊆ A)).trans ha
  simp only [subset_compl_iff_disjoint_right, disjoint_iff_inter_eq_empty, ← card_eq_zero]
  interval_cases h : (A ∩ T).card <;> norm_num [Nat.cast_choose_two] <;> ring

lemma complement_bound {v k : ℕ} {c : ℝ} (hk : 2 ≤ k) (hv : k ≤ v)
    (small : c ∈ admissible v k) : c ∈ admissible v (v-k) := by
  classical
  intro w
  let M : ℝ := k.choose 2
  have mp : 0 < M := by dsimp [M]; exact_mod_cast Nat.choose_pos hk
  let E := (univ : Finset (Fin v)).powersetCard 2
  let u := fun f => ∑ e ∈ E, w e * twoClass eᶜ (1-(k:ℝ)/2) (1-k+M) f
  have lift (j : ℕ) : moment k j u = M^j * moment (v-k) j w := by
    unfold moment
    rw [mul_sum]
    refine sum_bij' (fun t _ => tᶜ) (fun t _ => tᶜ) ?_ ?_ (by simp) (by simp) ?_
    · intro t ht; simp [card_compl, (mem_powersetCard.mp ht).2]
    · intro t ht; simp [card_compl, (mem_powersetCard.mp ht).2, Nat.sub_sub_self hv]
    intro t ht
    rw [← mul_pow]
    congr 1
    dsimp [u]
    rw [sum_comm]
    have sub : (E.filter (· ⊆ tᶜ)) = tᶜ.powersetCard 2 := by
      ext e; simp [E, and_comm]
    calc
      _ = ∑ e ∈ E, if e ⊆ tᶜ then M * w e else 0 := by
        refine sum_congr rfl fun e he => ?_
        rw [← mul_sum, avoid_score (mem_powersetCard.mp he).2.le (mem_powersetCard.mp ht).2 hk]
        split <;> simp [M,mul_comm]
      _ = _ := by rw [← sum_filter, sub, mul_sum]
  have bound := small u
  rw [lift 2, lift 4] at bound
  apply le_of_mul_le_mul_left _ (show 0 < M^4 by positivity)
  exact bound.trans_eq (by ring)

lemma avoided_moment {v k : ℕ} (A : Finset (Fin v)) (ha : A.card ≤ 2)
    (hk : 2 ≤ k) (j : ℕ) (hj : j ≠ 0) :
    moment k j (twoClass Aᶜ (1-(k:ℝ)/2) (1-k+(k.choose 2:ℝ))) =
    ((v-A.card).choose k : ℝ) * (k.choose 2:ℝ)^j := by
  classical
  have eq : ((univ : Finset (Fin v)).powersetCard k).filter (fun t => A ⊆ tᶜ) =
      Aᶜ.powersetCard k := by
    ext t
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and,
      subset_compl_iff_disjoint_right, disjoint_comm (a := A), and_comm]
  unfold moment
  calc
    _ = ∑ t ∈ (univ : Finset (Fin v)).powersetCard k,
        if A ⊆ tᶜ then (k.choose 2:ℝ)^j else 0 := by
      refine sum_congr rfl fun t ht => ?_
      rw [avoid_score ha (mem_powersetCard.mp ht).2 hk]
      split <;> simp [hj]
    _ = _ := by rw [← sum_filter, eq, sum_const, card_powersetCard, card_compl,
                      Fintype.card_fin, nsmul_eq_mul]

lemma unit_bound (v k : ℕ) : (1:ℝ) ∈ admissible v k := by
  intro w
  unfold moment
  rw [one_mul]
  simp_rw [show ∀ x : ℝ, x^4 = (x^2)^2 by intro x; ring]
  exact sum_sq_le_sq_sum_of_nonneg fun _ _ => sq_nonneg _

lemma achieve {v k : ℕ} {c : ℝ} (hc : c ∈ admissible v k)
    {w : Finset (Fin v) → ℝ} (hp : 0 < moment k 2 w)
    (he : c * moment k 2 w ^ 2 ≤ moment k 4 w) :
    IsLeast (admissible v k) (moment k 4 w / moment k 2 w ^ 2) := by
  have hp' := sq_pos_of_pos hp
  have eq := (div_eq_iff hp'.ne').mpr (le_antisymm (hc w) he)
  refine ⟨eq.symm ▸ hc, fun d hd => ?_⟩
  exact (div_le_iff₀ hp').mpr (hd w)

lemma avoid_optimum {v k t : ℕ} (hk : 2 ≤ k) (ht : t ≤ 2) (hv : k+t ≤ v)
    (bound : (1/((v-t).choose k : ℝ)) ∈ admissible v k) :
    ∃ (A : Finset (Fin v)) (a b : ℝ), 0 < moment k 2 (twoClass A a b) ∧
      IsLeast (admissible v k) (moment k 4 (twoClass A a b) / moment k 2 (twoClass A a b)^2) := by
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq (s := (univ : Finset (Fin v))) (n := t)
    (by simpa using show t ≤ v by omega)
  have sp : 0 < ((v-t).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ v-t)
  have mp : 0 < (k.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have pos : 0 < moment k 2 (twoClass Aᶜ (1-(k:ℝ)/2) (1-k+(k.choose 2:ℝ))) := by
    rw [avoided_moment A (ha.le.trans ht) hk 2 (by decide),ha]; positivity
  refine ⟨_,_,_,pos,achieve bound pos ?_⟩
  rw [avoided_moment A (ha.le.trans ht) hk 2 (by decide),avoided_moment A (ha.le.trans ht) hk 4 (by decide),ha]
  apply le_of_eq
  field_simp
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-506044.R2.lean (via LTS Wiki)
lemma cardinal_star {v k : ℕ} (A : Finset (Fin v)) (hc : A.card = 2) (hk : 2 ≤ k) :
    (((Finset.univ : Finset (Fin v)).powersetCard k).filter (A ⊆ ·)).card = (v-2).choose (k-2) := by
  rw [Finset.card_filter_powersetCard_subset _ _ _ (Finset.subset_univ _) (hc ▸ hk), hc]
  simp

lemma single_moment {v k : ℕ} (A : Finset (Fin v)) (hc : A.card = 2) (hk : 2 ≤ k)
    (j : ℕ) (hj : j ≠ 0) : moment k j (twoClass A 0 0) = ((v-2).choose (k-2) : ℝ) := by
  classical
  have hscore (t : Finset (Fin v)) : (∑ e ∈ t.powersetCard 2, twoClass A 0 0 e) =
      if A ⊆ t then 1 else 0 := by
    calc
      _ = ∑ e ∈ t.powersetCard 2, (if A = e then (1:ℝ) else 0) := by
        apply Finset.sum_congr rfl; intro e he
        have hec := (Finset.mem_powersetCard.mp he).2
        by_cases h : e ⊆ A
        · have eq := Finset.eq_of_subset_of_card_le h (by omega); simp [twoClass, eq]
        · have ne : A ≠ e := fun eq => h (eq ▸ Finset.Subset.rfl)
          simp [twoClass, h, ne]
      _ = _ := by simp [hc]
  simp only [moment, hscore, ite_pow, one_pow, zero_pow hj]
  rw [← cardinal_star A hc hk]; simp

end McKayPrior

namespace McKayReflection
open Finset OMA.S_mo_506044

/-- If a pure cut attains the sharp fourth moment, a single edge also attains it. -/
theorem pure_cut_comparison {v k : ℕ} (hk : 2 ≤ k) (hkv : k ≤ v) (B : Finset (Fin v)) :
    let w := fun e : Finset (Fin v) => if e ⊆ B then (0:ℝ) else if Disjoint e B then 0 else 1
    0 < moment k 2 w →
    IsLeast (admissible v k) (moment k 4 w / (moment k 2 w)^2) →
    ∃ D : Finset (Fin v), 0 < moment k 2 (twoClass D 0 0) ∧
      moment k 4 w / (moment k 2 w)^2 ≤
        moment k 4 (twoClass D 0 0) / (moment k 2 (twoClass D 0 0))^2 := by
  classical
  intro w hp hbest
  let S := (univ : Finset (Fin v)).powersetCard k
  let y (W : Finset (Fin v)) := ∑ e ∈ W.powersetCard 2, w e
  have hw (e : Finset (Fin v)) : 0 ≤ w e := by
    dsimp [w]
    split_ifs <;> norm_num
  have hnonneg (W : Finset (Fin v)) : 0 ≤ y W := sum_nonneg fun e _ => hw e
  obtain ⟨D,hD,hDpos⟩ : ∃ e : Finset (Fin v), e.card = 2 ∧ 0 < w e := by
    by_contra! h
    have hy (W : Finset (Fin v)) : y W = 0 :=
      sum_eq_zero fun e he => le_antisymm (h e (mem_powersetCard.mp he).2) (hw e)
    change 0 < ∑ W ∈ S, (y W)^2 at hp
    simp [hy] at hp
  let T := S.filter (D ⊆ ·)
  have hpos (W : Finset (Fin v)) (hW : W ∈ T) : 0 < y W := by
    have he : D ∈ W.powersetCard 2 := mem_powersetCard.mpr ⟨(mem_filter.mp hW).2,hD⟩
    exact hDpos.trans_le (single_le_sum (fun i _ => hw i) he)
  have hshift (t : ℝ) (p : ℕ) : moment k p (fun e => w e + t / (k.choose 2 : ℝ)) =
      ∑ W ∈ S, (y W + t)^p := by
    have hm : (k.choose 2 : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
    unfold moment
    apply sum_congr rfl
    intro W hW
    congr 1
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_powersetCard, (mem_powersetCard.mp hW).2]
    dsimp only [y]
    field_simp
  have hopt (t : ℝ) :
      (∑ W ∈ S, (y W+t)^4)*(∑ W ∈ S, (y W)^2)^2 ≤
        (∑ W ∈ S, (y W)^4)*(∑ W ∈ S, (y W+t)^2)^2 := by
    have h := hbest.1 (fun e => w e + t / (k.choose 2 : ℝ))
    rw [hshift t 4,hshift t 2] at h
    change (∑ W ∈ S, (y W + t)^4) ≤ (moment k 4 w / (moment k 2 w)^2) * _ at h
    calc
      _ ≤ ((moment k 4 w / (moment k 2 w)^2) * (∑ W ∈ S, (y W+t)^2)^2) *
          (moment k 2 w)^2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
      _ = _ := by change _ = moment k 4 w * _; field_simp [hp.ne']
  have hbound := MO506044Positive.support_bound S T y (filter_subset _ _) (fun W _ => hnonneg W) hpos hp hopt
  have npos : 0 < ((v-2).choose (k-2) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k-2 ≤ v-2)
  have ht : T.card = (v-2).choose (k-2) := McKayPrior.cardinal_star D hD hk
  change (T.card : ℝ) * moment k 4 w ≤ (moment k 2 w)^2 at hbound
  rw [ht] at hbound
  refine ⟨D, ?_, ?_⟩
  · rw [McKayPrior.single_moment D hD hk 2 (by decide)]; exact npos
  · rw [McKayPrior.single_moment D hD hk 2 (by decide), McKayPrior.single_moment D hD hk 4 (by decide)]
    rw [show ((v-2).choose (k-2) : ℝ) / ((v-2).choose (k-2) : ℝ)^2 =
        1 / ((v-2).choose (k-2) : ℝ) by field_simp]
    apply (div_le_div_iff₀ (sq_pos_of_pos hp) npos).mpr
    simpa only [mul_comm (moment k 4 w), one_mul] using hbound

end McKayReflection

namespace McKayReflection
open Finset OMA.S_mo_506044

/-- Reflection preserves the existence of a normalized two-class optimizer,
including the case where both within-class coefficients disappear. -/
theorem reflects_optimizer {v k l : ℕ} (hkl : v = k + l) (hk : 2 ≤ k) (hl : 2 ≤ l)
    (small : ∃ (A : Finset (Fin v)) (a b : ℝ), 0 < moment k 2 (twoClass A a b) ∧
      IsLeast (admissible v k) (moment k 4 (twoClass A a b) / moment k 2 (twoClass A a b)^2)) :
    ∃ (D : Finset (Fin v)) (α β : ℝ), 0 < moment l 2 (twoClass D α β) ∧
      IsLeast (admissible v l) (moment l 4 (twoClass D α β) / moment l 2 (twoClass D α β)^2) := by
  obtain ⟨A,a,b,hp,hbest⟩ := small
  obtain ⟨U,T,Z,h⟩ := complement_profile_moments hkl hl A 1 a b
  let w := fun e : Finset (Fin v) => if e ⊆ A then U else if Disjoint e A then Z else T
  have he (p : ℕ) : moment l p w = moment k p (twoClass A a b) := h p
  have hAdm : admissible v k = admissible v l := by
    ext c
    constructor
    · intro h
      have hc := McKayPrior.complement_bound hk (by omega : k ≤ v) h
      simpa only [show v-k=l by omega] using hc
    · intro h
      have hc := McKayPrior.complement_bound hl (by omega : l ≤ v) h
      simpa only [show v-l=k by omega] using hc
  have hpos : 0 < moment l 2 w := (he 2) ▸ hp
  have hopt : IsLeast (admissible v l) (moment l 4 w / moment l 2 w ^ 2) := by
    rw [← hAdm, he 4, he 2]
    exact hbest
  exact normalize_optimizer (pure_cut_comparison hl (by omega)) A U T Z hpos hopt

theorem optimizer_complement_iff {v k l : ℕ} (hkl : v = k + l) (hk : 2 ≤ k) (hl : 2 ≤ l) :
    (∃ (A : Finset (Fin v)) (a b : ℝ), 0 < moment k 2 (twoClass A a b) ∧
      IsLeast (admissible v k) (moment k 4 (twoClass A a b) / moment k 2 (twoClass A a b)^2)) ↔
    (∃ (A : Finset (Fin v)) (a b : ℝ), 0 < moment l 2 (twoClass A a b) ∧
      IsLeast (admissible v l) (moment l 4 (twoClass A a b) / moment l 2 (twoClass A a b)^2)) :=
  ⟨reflects_optimizer hkl hk hl, reflects_optimizer (by omega) hl hk⟩

end McKayReflection

namespace OMA.R_mo_506044_R4
open Finset OMA.S_mo_506044

/-- Strict lower-half slices. All three weights may be chosen freely. -/
def H1 : Prop := ∀ v k : ℕ, 3 ≤ k → 2*k < v →
    ∃ (A : Finset (Fin v)) (u t z : ℝ),
      let w := fun e : Finset (Fin v) => if e ⊆ A then u else if Disjoint e A then z else t
      0 < moment k 2 w ∧ IsLeast (admissible v k) (moment k 4 w / moment k 2 w ^ 2)

/-- The balanced slices, on which taking complements is an involution of the same slice. -/
def H2 : Prop := ∀ k : ℕ, 3 ≤ k →
    ∃ (A : Finset (Fin (2*k))) (u t z : ℝ),
      let w := fun e : Finset (Fin (2*k)) => if e ⊆ A then u else if Disjoint e A then z else t
      0 < moment k 2 w ∧ IsLeast (admissible (2*k) k) (moment k 4 w / moment k 2 w ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_mo_506044.main := by
  intro lower balanced v k hk hv
  by_cases edge : v-k ≤ 2
  · apply McKayPrior.avoid_optimum (t := v-k) hk edge (by omega)
    simpa [Nat.sub_sub_self hv] using McKayPrior.unit_bound v k
  by_cases pair : k = 2
  · subst k
    obtain ⟨D,_,hD⟩ := exists_subset_card_eq (s := (univ : Finset (Fin v))) (n := 2)
      (by simpa using hv)
    have hp : 0 < moment 2 2 (twoClass D 0 0) := by
      rw [McKayPrior.single_moment D hD (by decide) 2 (by decide)]; simp
    refine ⟨D,0,0,hp,McKayPrior.achieve (McKayPrior.unit_bound v 2) hp ?_⟩
    rw [McKayPrior.single_moment D hD (by decide) 2 (by decide),
      McKayPrior.single_moment D hD (by decide) 4 (by decide)]
    simp
  have small (r : ℕ) (hr : 3 ≤ r) (hhalf : 2*r ≤ v) :
      ∃ (A : Finset (Fin v)) (a b : ℝ), 0 < moment r 2 (twoClass A a b) ∧
        IsLeast (admissible v r) (moment r 4 (twoClass A a b) / moment r 2 (twoClass A a b)^2) := by
    have hx : ∃ (A : Finset (Fin v)) (u t z : ℝ),
        let w := fun e : Finset (Fin v) => if e ⊆ A then u else if Disjoint e A then z else t
        0 < moment r 2 w ∧ IsLeast (admissible v r) (moment r 4 w / moment r 2 w^2) := by
      rcases lt_or_eq_of_le hhalf with h | h
      · exact lower v r hr h
      · subst v
        exact balanced r hr
    obtain ⟨A,u,t,z,hp,hopt⟩ := hx
    exact McKayReflection.normalize_optimizer (McKayReflection.pure_cut_comparison (by omega) (by omega)) A u t z hp hopt
  by_cases hhalf : 2*k ≤ v
  · exact small k (by omega) hhalf
  · exact (McKayReflection.optimizer_complement_iff (k := v-k) (l := k) (by omega) (by omega) hk).mp
      (small (v-k) (by omega) (by omega))

end OMA.R_mo_506044_R4
