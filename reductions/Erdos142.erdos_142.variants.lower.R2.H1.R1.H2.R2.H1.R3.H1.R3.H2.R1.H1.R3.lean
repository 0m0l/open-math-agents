import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R1
import Mathlib.Combinatorics.Additive.AP.Three.Behrend

/-! Reduce the cubic comparison to a dense set with no heavy affine subprogression.
A cyclic three-free alphabet in any radix supplies an interval amplification
factor. Six digits modulo nineteen give constant one for the eight-digit family.
The sparse obligation is proved using Behrend's lower bound.

The affine restriction and strong induction adapt the ternary reduction in PR
#72227. The bridge to Mathlib's zero-based Roth number follows the sibling
reduction ending H2.R2.H1.R1. -/

-- Credit: @ledester
namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R1_H1_R3

open Finset Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R2 (extremizer no_positive_step card_le_maxCard maxCard_monotone)
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1 (free_of_noAP)

/-- Multiplication of the interval extremal number by a cyclic three-free digit set. -/
theorem digit_lift (b M : ℕ) (D : Finset ℕ) (hb : 0 < b)
    (hd : D ⊆ range b)
    (cyclic : ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, (x+z)%b = (y+y)%b → x=y ∧ y=z) :
    D.card * r 3 M ≤ r 3 (b*M) := by
  classical
  obtain ⟨S,inside,free,sz⟩ := extremizer (k:=3) (by decide) M
  let enc (p : ℕ × ℕ) := b*(p.1-1)+p.2+1
  let B := (S ×ˢ D).image enc
  have rem (u e : ℕ) : (b*(u-1)+e)%b = e%b := by simp
  have inj : Set.InjOn enc (↑(S ×ˢ D)) := by
    rintro ⟨u,e⟩ hu ⟨v,f⟩ hv eq
    obtain ⟨us,ed⟩ := mem_product.mp hu
    obtain ⟨vs,fd⟩ := mem_product.mp hv
    change b*(u-1)+e+1 = b*(v-1)+f+1 at eq
    have ef := congrArg (fun t : ℕ => t%b) (Nat.add_right_cancel eq)
    change (b*(u-1)+e)%b = (b*(v-1)+f)%b at ef
    rw [rem,rem,Nat.mod_eq_of_lt (mem_range.mp (hd ed)),Nat.mod_eq_of_lt (mem_range.mp (hd fd))] at ef
    change e=f at ef
    subst f
    have mulEq := Nat.add_right_cancel (Nat.add_right_cancel eq)
    have high := Nat.eq_of_mul_eq_mul_left hb mulEq
    have h1 : 1 ≤ u := (mem_Icc.mp (inside us)).1
    have h2 : 1 ≤ v := (mem_Icc.mp (inside vs)).1
    exact Prod.ext (by change u=v; omega) rfl
  have sub : B ⊆ Icc 1 (b*M) := by
    intro t ht
    obtain ⟨⟨u,e⟩,h,rfl⟩ := mem_image.mp ht
    obtain ⟨us,ed⟩ := mem_product.mp h
    obtain ⟨one,up⟩ := mem_Icc.mp (inside us)
    have eb := mem_range.mp (hd ed)
    change 1 ≤ u at one
    change u ≤ M at up
    change e < b at eb
    have step : b*(u-1)+b = b*u := by
      rw [← Nat.mul_succ, show (u-1).succ=u by omega]
    have := Nat.mul_le_mul_left b up
    change b*(u-1)+e+1 ∈ Icc 1 (b*M)
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have decode {t : ℕ} (ht : t ∈ B) :
      ∃ u ∈ S, ∃ e ∈ D, b*(u-1)+e+1=t := by
    obtain ⟨⟨u,e⟩,h,rfl⟩ := mem_image.mp ht
    exact ⟨u,(mem_product.mp h).1,e,(mem_product.mp h).2,rfl⟩
  have clean : (B : Set ℕ).IsAPOfLengthFree 3 := by
    apply free_of_noAP (by decide)
    rintro ⟨a,d,dp,all⟩
    obtain ⟨u,us,e,ed,ex⟩ := decode (by simpa using all 0 (by decide))
    obtain ⟨v,vs,f,fd,ey⟩ := decode (by simpa using all 1 (by decide))
    obtain ⟨w,ws,g,gd,ez⟩ := decode (all 2 (by decide))
    have mid : (b*(u-1)+e)+(b*(w-1)+g) = (b*(v-1)+f)+(b*(v-1)+f) := by omega
    have low (u v e f : ℕ) : ((b*(u-1)+e)+(b*(v-1)+f))%b = (e+f)%b := by
      rw [show b*(u-1)+e+(b*(v-1)+f) = b*((u-1)+(v-1))+(e+f) by ring]
      simp
    have eq := congrArg (fun t : ℕ => t%b) mid
    change ((b*(u-1)+e)+(b*(w-1)+g))%b = ((b*(v-1)+f)+(b*(v-1)+f))%b at eq
    rw [low,low] at eq
    obtain ⟨rfl,rfl⟩ := cyclic e ed f fd g gd eq
    have high : b*((u-1)+(w-1)) = b*((v-1)+(v-1)) := by
      rw [Nat.mul_add,Nat.mul_add]; omega
    have middle := Nat.eq_of_mul_eq_mul_left hb high
    have u1 := (mem_Icc.mp (inside us)).1
    have v1 := (mem_Icc.mp (inside vs)).1
    have w1 := (mem_Icc.mp (inside ws)).1
    have uv : u < v := by
      by_contra! contrary
      have := Nat.mul_le_mul_left b (Nat.sub_le_sub_right contrary 1)
      omega
    apply no_positive_step (by decide : 1 < 3) free
    refine ⟨u,v-u,by omega,?_⟩
    intro i hi
    interval_cases i
    · simpa using us
    · simpa [show u+(v-u)=v by omega] using vs
    · simpa [show u+2*(v-u)=w by omega] using ws
  have size : B.card = D.card*r 3 M := by
    change ((S ×ˢ D).image enc).card = _
    rw [card_image_iff.mpr inj, card_product, sz, Nat.mul_comm]
  rw [← size]
  exact card_le_maxCard sub clean

theorem lift19 (M : ℕ) : 6 * r 3 M ≤ r 3 (19*M) := by
  let digits19 : Finset ℕ := {0,1,3,12,14,15}
  have cyclic : ∀ x ∈ digits19, ∀ y ∈ digits19, ∀ z ∈ digits19,
      (x+z)%19=(y+y)%19 → x=y ∧ y=z := by decide
  exact digit_lift 19 M digits19 (by decide) (by decide) cyclic

/-- Every translated base-19 family of size at most eight to the m has
the desired cubic bound with constant one when N is at least nineteen to the m. -/
theorem eight_digit_cubic {N m : ℕ} {A : Finset ℕ}
    (len : 19^m ≤ N) (size : A.card ≤ 8^m) : A.card^3 ≤ N*(r 3 N)^2 := by
  have iter : ∀ n : ℕ, 6^n ≤ r 3 (19^n) := by
    intro n
    induction n with
    | zero =>
      have sub : ({1} : Finset ℕ) ⊆ Icc 1 1 := by simp
      have free : (↑({1} : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
        apply free_of_noAP (by decide)
        rintro ⟨a,d,hd,all⟩
        have h0 := all 0 (by decide)
        have h1 := all 1 (by decide)
        simp at h0 h1
        omega
      simpa using card_le_maxCard sub free
    | succ n ih =>
      simpa [pow_succ, Nat.mul_comm] using (Nat.mul_le_mul_left 6 ih).trans (lift19 (19^n))
  have bound := (iter m).trans (OMA.R_Erdos142_erdos_142_variants_lower_R2.maxCard_monotone 3 len)
  calc
    A.card^3 ≤ (8^m)^3 := Nat.pow_le_pow_left size _
    _ = (8^3)^m := by rw [← pow_mul, ← pow_mul, Nat.mul_comm m 3]
    _ ≤ (19*6^2)^m := Nat.pow_le_pow_left (by decide) _
    _ = 19^m*(6^m)^2 := by rw [mul_pow,← pow_mul, ← pow_mul, Nat.mul_comm 2 m]
    _ ≤ N*(r 3 N)^2 := by gcongr

lemma roth_le_event (N : ℕ) : rothNumberNat N ≤ r 3 N := by
  obtain ⟨A,bounds,size,free⟩ := rothNumberNat_spec N
  let S := A.image (fun x => x+1)
  have ssub : S ⊆ Icc 1 N := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    have xn := Finset.mem_range.mp (bounds hx)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have no := OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (V:=S) (k:=3) (by decide)
  have fs : (S : Set ℕ).IsAPOfLengthFree 3 := by
    apply no
    rintro ⟨a,d,dp,all⟩
    obtain ⟨x,hx,ex⟩ := Finset.mem_image.mp (all 0 (by decide))
    obtain ⟨y,hy,ey⟩ := Finset.mem_image.mp (all 1 (by decide))
    obtain ⟨z,hz,ez⟩ := Finset.mem_image.mp (all 2 (by decide))
    have mid : x=y := free hx hy hz (by omega)
    omega
  have sc : S.card = A.card := Finset.card_image_of_injective _ (fun a b e => Nat.add_right_cancel e)
  have st : S.card ≤ r 3 N := OMA.R_Erdos142_erdos_142_variants_lower_R2.card_le_maxCard ssub fs
  omega

/-- The sparse regime of the exact cubic comparison, with constant one. -/
theorem sparse_cubic {N : ℕ} {A : Finset ℕ}
    (small : (A.card : ℝ) ≤ (N : ℝ) * Real.exp (-(8/3 : ℝ) * Real.sqrt (Real.log N))) :
    A.card ^ 3 ≤ N * (r 3 N) ^ 2 := by
  have hbase : (N : ℝ) * Real.exp (-4 * Real.sqrt (Real.log N)) ≤ (r 3 N : ℝ) :=
    (Behrend.roth_lower_bound (N := N)).trans (by exact_mod_cast roth_le_event N)
  have hpow : (Real.exp (-(8/3 : ℝ) * Real.sqrt (Real.log N)))^3 =
      (Real.exp (-4 * Real.sqrt (Real.log N)))^2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    ring
  have h : (A.card : ℝ)^3 ≤ (N : ℝ) * (r 3 N : ℝ)^2 := calc
    _ ≤ ((N : ℝ) * Real.exp (-(8/3 : ℝ) * Real.sqrt (Real.log N)))^3 := by gcongr
    _ = (N : ℝ) * ((N : ℝ) * Real.exp (-4 * Real.sqrt (Real.log N)))^2 := by
      rw [mul_pow, hpow]; ring
    _ ≤ _ := by gcongr
  exact_mod_cast h

theorem free_on_progression {A : Finset ℕ}
    (hf : (A : Set ℕ).IsAPOfLengthFree 4) (M a s : ℕ) (hs : 0 < s) :
    (↑((Icc 1 M).filter (fun x => a + s * (x - 1) ∈ A)) : Set ℕ).IsAPOfLengthFree 4 := by
  apply free_of_noAP (by decide)
  rintro ⟨b, d, hd, points⟩
  have hb : 1 ≤ b := by
    have hb' := (mem_Icc.mp (mem_filter.mp (points 0 (by decide))).1).1
    simpa using hb'
  apply no_positive_step (by decide : 1 < 4) hf
  refine ⟨a + s * (b - 1), s * d, Nat.mul_pos hs hd, ?_⟩
  intro i hi
  have hpoint := (mem_filter.mp (points i hi)).2
  have sub_eq : b + i * d - 1 = (b - 1) + i * d := by omega
  rw [sub_eq] at hpoint
  have eqn : a + s * (b - 1 + i * d) = a + s * (b - 1) + i * (s * d) := by ring
  rw [← eqn]
  exact hpoint

/-- The absolute Behrend cutoff, independent of four-term freeness. -/
def H1 : Prop :=
  ∀ (N : ℕ) (A : Finset ℕ),
    (A.card : ℝ) ≤ (N : ℝ) * Real.exp (-(8/3 : ℝ) * Real.sqrt (Real.log N)) →
    A.card^3 ≤ N*(r 3 N)^2

/-- Only dense sets without a heavy affine subprogression remain. The scale
factor is certified by any cyclic three-free digit alphabet in any radix. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (N : ℝ) * Real.exp (-(8/3 : ℝ) * Real.sqrt (Real.log N)) < A.card →
    (∀ (b M a s : ℕ) (D : Finset ℕ), 0 < b → 0 < M → M < N → b*M ≤ N → 0 < s →
      D ⊆ range b →
      (∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, (x+z)%b = (y+y)%b → x=y ∧ y=z) →
      N * D.card^2 * ((Icc 1 M).filter (fun x => a+s*(x-1) ∈ A)).card^3 < M*A.card^3) →
    A.card^3 ≤ K*N*(r 3 N)^2

theorem sparse_case : H1 := fun _ _ small => sparse_cubic small

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R1.H1 := by
  rintro sparse ⟨C, dense⟩
  let K := max 1 C
  refine ⟨K, ?_⟩
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro A hN inside free
    by_cases small : (A.card : ℝ) ≤ (N : ℝ) * Real.exp (-(8/3 : ℝ)*Real.sqrt (Real.log N))
    · have enough : 1*N*(r 3 N)^2 ≤ K*N*(r 3 N)^2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left 1 C))
      exact (sparse N A small).trans (by simpa using enough)
    by_contra! oversized
    have regular : ∀ (b M a s : ℕ) (D : Finset ℕ), 0 < b → 0 < M → M < N →
        b*M ≤ N → 0 < s → D ⊆ range b →
        (∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, (x+z)%b = (y+y)%b → x=y ∧ y=z) →
        N*D.card^2*((Icc 1 M).filter (fun x => a+s*(x-1) ∈ A)).card^3 < M*A.card^3 := by
      intro b M a s D hb hM hMN len hs digits cyclic
      by_contra! heavy
      let B := (Icc 1 M).filter (fun x => a+s*(x-1) ∈ A)
      have sub : B ⊆ Icc 1 M := filter_subset _ _
      have inductiveBound := ih M hMN B hM sub (free_on_progression free M a s hs)
      have amp := (digit_lift b M D hb digits cyclic).trans (maxCard_monotone 3 len)
      have bound : M*A.card^3 ≤ M*(K*N*(r 3 N)^2) := calc
        _ ≤ N*D.card^2*B.card^3 := heavy
        _ ≤ N*D.card^2*(K*M*(r 3 M)^2) := Nat.mul_le_mul_left _ inductiveBound
        _ = M*(K*N*(D.card*r 3 M)^2) := by ring
        _ ≤ _ := by gcongr
      exact (not_le_of_gt oversized) (Nat.le_of_mul_le_mul_left bound hM)
    have result := dense N A hN inside free (lt_of_not_ge small) regular
    exact (not_le_of_gt oversized)
      (result.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right 1 C))))

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R1_H1_R3
