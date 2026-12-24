import OMAReductions.R_oeis_a191837_R1
import Mathlib

/-!
Credit: @Zihanbubu
Source: https://oeis.org/A191837

Use the forms i*t ± r for 1 ≤ i ≤ k. No two linear parts are
proportional. Modulo every prime, (t,r)=(0,1) avoids all zeros.
Compare Tao and Teräväinen, arXiv:2107.02158, Thm 1.6 on a box
with t of order h^6 and 0 < 2*r < t. Its positive main term has
order h^12. Dividing by the logarithmic weights and averaging over t
suggests H1 below: prime powers of exponent ≥ 2 are squares times
cubes. The analytic estimate is NOT formalized here.

We prove H2 and remove all exceptional values at the cost of O_k(h^5)
shifts r. The first n pairs then have the exact target sum, and their
partners occur at the reflected slopes n*(n+1)-i.
-/
namespace OMA.R_oeis_a191837_R1_H1_R1

open Finset OMA.S_oeis_a191837
open scoped Classical

def H1 : Prop :=
  let W := fun z : ℕ => z.Prime ∨ ∃ a b : ℕ, z = a^2 * b^3
  ∀ k : ℕ, 0 < k → ∀ C : ℕ, ∃ h : ℕ, 0 < h ∧ ∃ t ≤ h^6,
    C * h^5 < ((Icc 1 t).filter fun r => 2*r < t ∧
      ∀ i ∈ Icc 1 k, W (i*t+r) ∧ W (i*t-r)).card

def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∀ h : ℕ,
    ((Icc 1 (k*h^6)).filter fun z => ∃ a b : ℕ, z = a^2 * b^3).card ≤ k^2 * h^5

lemma sparse : H2 := by
  intro k hk h
  let Q := Icc 1 (k*h^3) ×ˢ Icc 1 (k*h^2)
  have sub : ((Icc 1 (k*h^6)).filter fun z => ∃ a b : ℕ, z = a^2*b^3) ⊆
      Q.image (fun p => p.1^2 * p.2^3) := by
    intro z hz
    obtain ⟨hm,a,b,rfl⟩ := mem_filter.mp hz
    obtain ⟨hpos,hu⟩ := mem_Icc.mp hm
    have ha : 0 < a := by
      by_contra! hh
      simp [show a = 0 by omega] at hpos
    have hb : 0 < b := by
      by_contra! hh
      simp [show b = 0 by omega] at hpos
    have aa : a ≤ k*h^3 := by
      apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      calc
        _ ≤ a^2*b^3 := Nat.le_mul_of_pos_right _ (by positivity)
        _ ≤ k*h^6 := hu
        _ ≤ k^2*h^6 := Nat.mul_le_mul_right _ (by nlinarith)
        _ = _ := by ring
    have bb : b ≤ k*h^2 := by
      apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
      calc
        _ ≤ a^2*b^3 := Nat.le_mul_of_pos_left _ (by positivity)
        _ ≤ k*h^6 := hu
        _ ≤ k^3*h^6 := Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : (3 : ℕ) ≠ 0) k)
        _ = _ := by ring
    exact mem_image.mpr ⟨(a,b),mem_product.mpr
      ⟨mem_Icc.mpr ⟨ha,aa⟩,mem_Icc.mpr ⟨hb,bb⟩⟩,rfl⟩
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  simp only [Q, card_product, Nat.card_Icc, Nat.add_sub_cancel]
  exact le_of_eq (by ring)

lemma pattern (h₁ : H1) (h₂ : H2) (k : ℕ) (hk : 0 < k) :
    ∃ t r : ℕ, 0 < r ∧ 2*r < t ∧
      ∀ i ∈ Icc 1 k, (i*t+r).Prime ∧ (i*t-r).Prime := by
  obtain ⟨h,_,t,ht,hc⟩ := h₁ k hk (k * (k+1)^2)
  let D := (Icc 1 ((k+1)*h^6)).filter fun z => ∃ a b : ℕ, z = a^2*b^3
  let F := (Icc 1 k ×ˢ D).image fun p => Nat.dist (p.1*t) p.2
  have hf : F.card ≤ k * (k+1)^2 * h^5 := by
    refine card_image_le.trans ?_
    rw [card_product,Nat.card_Icc,Nat.add_sub_cancel,mul_assoc]
    exact Nat.mul_le_mul_left _ (h₂ (k+1) (by omega) h)
  obtain ⟨r,hr,avoid⟩ := exists_mem_notMem_of_card_lt_card (hf.trans_lt hc)
  obtain ⟨hm,htr,hw⟩ := mem_filter.mp hr
  have rp : 0 < r := (mem_Icc.mp hm).1
  refine ⟨t,r,rp,htr,?_⟩
  intro i hi
  obtain ⟨il,iu⟩ := mem_Icc.mp hi
  have lo : t ≤ i*t := Nat.le_mul_of_pos_left _ il
  have up := Nat.mul_le_mul_right t iu
  have bd := Nat.mul_le_mul_left (k+1) ht
  rw [add_mul,one_mul] at bd
  constructor
  · rcases (hw i hi).1 with p|e
    · exact p
    · exact (avoid (mem_image.mpr ⟨(i,i*t+r),mem_product.mpr
        ⟨hi,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,e⟩⟩,
        by simp only [Nat.dist]; omega⟩)).elim
  · rcases (hw i hi).2 with p|e
    · exact p
    · exact (avoid (mem_image.mpr ⟨(i,i*t-r),mem_product.mpr
        ⟨hi,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,e⟩⟩,
        by simp only [Nat.dist]; omega⟩)).elim

lemma build {n t r : ℕ} (hn : 3 ≤ n) (hr : 0 < r) (ht : 2*r < t)
    (hp : ∀ i ∈ Icc 1 (n*(n+1)), (i*t+r).Prime ∧ (i*t-r).Prime) :
    Rep n (n*(n+1)*t) := by
  let I := range n
  let f := fun j : ℕ => (j+1)*t+r
  let g := fun j : ℕ => (j+1)*t-r
  have step (j l : ℕ) (hjl : j < l) : (j+1)*t+t ≤ (l+1)*t := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right t (by omega)
  have lo (j : ℕ) : t ≤ (j+1)*t := Nat.le_mul_of_pos_left _ (by omega)
  have hf : Function.Injective f := by
    intro i j e
    unfold f at e
    rcases lt_trichotomy i j with h|h|h
    · have := step i j h; omega
    · exact h
    · have := step j i h; omega
  have hg : Function.Injective g := by
    intro i j e
    unfold g at e
    have := lo i
    have := lo j
    rcases lt_trichotomy i j with h|h|h
    · have := step i j h; omega
    · exact h
    · have := step j i h; omega
  have dis : Disjoint (I.image f) (I.image g) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,e⟩ := mem_image.mp hy
    unfold f g at e
    rcases lt_trichotomy i j with h|h|h
    · have := step i j h; omega
    · subst j; omega
    · have := step j i h; omega
  have valid (i : ℕ) (hi : i ∈ I) :
      (f i).Prime ∧ (g i).Prime ∧ 2*f i < n*(n+1)*t ∧ 2*g i < n*(n+1)*t ∧
      (n*(n+1)*t-f i).Prime ∧ (n*(n+1)*t-g i).Prime := by
    have h := mem_range.mp hi
    have large : 2*(i+1)+1 ≤ n*(n+1) := by nlinarith
    have hbd := Nat.mul_le_mul_right t large
    rw [add_mul,one_mul,mul_assoc] at hbd
    have hl := lo i
    have ha := hp (i+1) (mem_Icc.mpr ⟨by omega,by omega⟩)
    have hb := hp (n*(n+1)-(i+1)) (mem_Icc.mpr ⟨by omega,by omega⟩)
    rw [Nat.sub_mul] at hb
    unfold f g
    refine ⟨ha.1,ha.2,by omega,by omega,?_,?_⟩
    · convert hb.2 using 1
      omega
    · convert hb.1 using 1
      omega
  refine ⟨I.image f ∪ I.image g,?_,?_,?_⟩
  · rw [card_union_of_disjoint dis,card_image_of_injective _ hf,card_image_of_injective _ hg]
    simp [I,two_mul]
  · intro p hp'
    rcases mem_union.mp hp' with h|h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      obtain ⟨p,_,l,_,q,_⟩ := valid i hi
      exact ⟨p,l,q⟩
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      obtain ⟨_,p,_,l,_,q⟩ := valid i hi
      exact ⟨p,l,q⟩
  · rw [sum_union dis,sum_image hf.injOn,sum_image hg.injOn,← sum_add_distrib]
    calc
      _ = ∑ i ∈ I, (i+1)*2*t := by
        apply sum_congr rfl
        intro i _
        have := lo i
        unfold f g
        rw [mul_right_comm]
        omega
      _ = _ := by
        rw [← sum_mul,← sum_mul,sum_add_distrib,sum_const,smul_eq_mul,mul_one]
        unfold I
        rw [card_range,add_mul,sum_range_id_mul_two]
        have : n * (n-1) + n*2 = n*(n+1) := by
          rw [← mul_add,show n-1+2=n+1 by omega]
        rw [this]

theorem main : H1 → H2 → OMA.R_oeis_a191837_R1.H1 := by
  intro h₁ h₂ n hn
  obtain ⟨t,r,hr,ht,hp⟩ := pattern h₁ h₂ (n*(n+1)) (by positivity)
  refine ⟨n*(n+1)*t,?_,build hn hr ht hp⟩
  rcases Nat.even_or_odd n with h|h
  · exact (h.mul_right _).mul_right _
  · exact ((show Even (n+1) by obtain ⟨m,hm⟩ := h; exact ⟨m+1,by omega⟩).mul_left _).mul_right _

end OMA.R_oeis_a191837_R1_H1_R1
