import OMAReductions.R_oeis_a214018_R1
import Mathlib

/-!
Credit: @Zihanbubu
Source: OEIS A214018
Window comparison for the last-hit criterion of @dysfunctionalsapien.
Keep only O(log log X) exponents. All remaining hits are multiples
of one spacing, so their influence can be bounded without a sieve.
-/
namespace OMA.R_oeis_a214018_R1_H2_R1
open Finset Filter
open scoped Classical Topology

def H1 : Prop :=
  let Q := fun K x : ℕ => ∃ b : ℕ, b.Prime ∧ b ≤ x ∧
    ∀ m q : ℕ, m ≤ K → q.Prime → 2^m*q ≤ x → 2^m*q ≤ b
  ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    let L := Nat.log 2 X + 1
    let K := (Nat.log 2 L + 1)*3
    |(((range X).filter (Q K)).card : ℝ) / X - c| < ε

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    let L := Nat.log 2 X + 1
    (((range X).filter fun x => ¬ ∃ p : ℕ, p.Prime ∧ p ≤ x ∧
      x ≤ p + L^2).card : ℝ) / X < ε

def H3 : Prop :=
  ∀ X P W : ℕ, 0 < P →
    P * ((range X).filter fun x => ∃ y : ℕ, 0 < y ∧ P ∣ y ∧ y ≤ x ∧ x ≤ y+W).card ≤
      X * (W+1)

lemma spacing : H3 := by
  intro X P W hp
  let S := (range X).filter fun x => ∃ y : ℕ, 0 < y ∧ P ∣ y ∧ y ≤ x ∧ x ≤ y+W
  have sub : S ⊆ (Icc 1 (X/P)).biUnion (fun t => Icc (t*P) (t*P+W)) := by
    intro x hx
    obtain ⟨h,y,hy,⟨t,rfl⟩,l,r⟩ := mem_filter.mp hx
    have u := mem_range.mp h
    have ht : 0 < t := Nat.pos_of_ne_zero fun z => by simp [z] at hy
    rw [mul_comm P t] at l r
    exact mem_biUnion.mpr ⟨t,mem_Icc.mpr ⟨ht,(Nat.le_div_iff_mul_le hp).mpr (by omega)⟩,
      mem_Icc.mpr ⟨l,r⟩⟩
  have bound : S.card ≤ X/P * (W+1) := by
    refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
    have e (t : ℕ) : (Icc (t*P) (t*P+W)).card = W+1 := by rw [Nat.card_Icc];omega
    simp only [e,sum_const,Nat.card_Icc,Nat.add_sub_cancel,smul_eq_mul,le_refl]
  calc
    _ ≤ P * (X/P * (W+1)) := Nat.mul_le_mul_left _ bound
    _ ≤ _ := by
      rw [← mul_assoc,mul_comm P]
      exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a214018_R1.H2 := by
  intro finiteScale emptyWindows sp
  obtain ⟨c,hc,hc',h⟩ := finiteScale
  refine ⟨c,hc,hc',Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  have hd : 0 < ε/3 := by positivity
  obtain ⟨D,hD⟩ := exists_nat_gt (2/(ε/3))
  filter_upwards [emptyWindows _ hd,h _ hd,eventually_ge_atTop (2^D)] with X E B hX
  let L := Nat.log 2 X + 1
  let K := (Nat.log 2 L + 1)*3
  let J := 2^K
  have xl : 0 < X := lt_of_lt_of_le (by positivity) hX
  have jp : 0 < J := by unfold J;positivity
  have lp : 0 < L := Nat.succ_pos _
  have lj : L^3 ≤ J := by
    unfold J K
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L).le _
  have eL : 2 < ε/3 * L := by
    rw [mul_comm,← div_lt_iff₀ hd]
    exact hD.trans (by exact_mod_cast (show D < L from Nat.lt_succ_of_le
      (Nat.le_log_of_pow_le (by decide) hX)))
  let P := fun x : ℕ => ∃ b : ℕ, b.Prime ∧ b ≤ x ∧
    ∀ m q : ℕ, q.Prime → 2^m*q ≤ x → 2^m*q ≤ b
  let Q := fun x : ℕ => ∃ b : ℕ, b.Prime ∧ b ≤ x ∧
    ∀ m q : ℕ, m ≤ K → q.Prime → 2^m*q ≤ x → 2^m*q ≤ b
  let U := fun x : ℕ => ¬ ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ p + L^2
  let V := fun x : ℕ => ∃ y : ℕ, 0 < y ∧ J ∣ y ∧ y ≤ x ∧ x ≤ y + L^2
  let f := fun S : Finset ℕ => (S.card:ℝ) / X
  let R := range X
  have pq : f (R.filter P) ≤ f (R.filter Q) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    norm_cast
    apply card_le_card
    intro x hx
    obtain ⟨hx,b,hp,hl,hm⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,b,hp,hl,fun m q _ => hm m q⟩
  have cover : R.filter Q ⊆ (R.filter P ∪ R.filter U) ∪ R.filter V := by
    intro x hx
    obtain ⟨hx,b,hp,hl,hm⟩ := mem_filter.mp hx
    by_cases bad : U x
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,bad⟩))
    by_cases big : V x
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,big⟩)
    obtain ⟨p,pp,px,near⟩ := not_not.mp bad
    have pb : p ≤ b := by simpa using hm 0 p (by omega) pp (by simpa using px)
    refine mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,b,hp,hl,?_⟩))
    intro m q prime le
    by_cases low : m ≤ K
    · exact hm m q low prime le
    by_contra! no
    have hq := prime.pos
    exact big ⟨2^m*q,by positivity,dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : K ≤ m)) _,
      le,by omega⟩
  have bound : f (R.filter Q) ≤ f (R.filter P) + f (R.filter U) + f (R.filter V) := by
    have ct := (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) le_rfl))
    unfold f
    rw [← add_div,← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast ct) (by positivity)
  change f (R.filter U) < ε/3 at E
  have T : f (R.filter V) < ε/3 := by
    have xx : (0:ℝ) < X := by positivity
    have jj : (0:ℝ) < J := by positivity
    have ll : (1:ℝ) ≤ L := by exact_mod_cast lp
    have l3 : (L:ℝ)^3 ≤ J := by exact_mod_cast lj
    have t : (L:ℝ)^2 + 1 < ε/3 * J := by
      have z := mul_lt_mul_of_pos_right eL (show 0 < (L:ℝ)^2 by positivity)
      nlinarith [mul_le_mul_of_nonneg_left l3 hd.le]
    have q : (J:ℝ) * (R.filter V).card ≤ X * ((L:ℝ)^2+1) := by
      exact_mod_cast sp X J (L^2) jp
    apply (div_lt_iff₀ xx).mpr
    apply lt_of_mul_lt_mul_left _ jj.le
    exact q.trans_lt (by linarith only [mul_lt_mul_of_pos_left t xx])
  change |f (R.filter Q) - c| < ε/3 at B
  rw [Real.dist_eq]
  change |f (R.filter P)-c| < ε
  rw [abs_lt] at B ⊢
  constructor <;> linarith

end OMA.R_oeis_a214018_R1_H2_R1
