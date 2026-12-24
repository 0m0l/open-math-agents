import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Remove antipodal pairs in a coset of size twenty-four

Pair points in the same class modulo half the modulus. Faithfulness of each
unit character makes its values opposite on a pair. The remaining set
injects into twelve classes and has identical unit character sums.
-/


open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset
namespace LinearAntipodal

private lemma chi_mul_eq_chi_one {N : ℕ} [NeZero N] (y x : ZMod N) :
    chi N y x = chi N 1 (y * x) := by
  have h1 : (((x.val * y.val : ℕ) : ℤ) : ZMod N) = x * y := by
    simp [Nat.cast_mul]
  have h2 : (((x.val * y.val : ℕ) : ℤ) : ZMod N) = (y * x) * 1 := by
    simp [Nat.cast_mul, mul_comm]
  rw [chi_eq_exp_of_intCast y x _ h1, chi_eq_exp_of_intCast 1 (y * x) _ h2]

private lemma chi_eq_one_iff {N : ℕ} [NeZero N] (y x : ZMod N) :
    chi N y x = 1 ↔ y * x = 0 := by
  constructor
  · intro h
    by_contra hne
    exact chi_one_ne_one hne (by rw [← chi_mul_eq_chi_one]; exact h)
  · intro h
    rw [chi_mul_eq_chi_one, h, chi_zero_right]


private lemma faithful {M : ℕ} [NeZero M] (u : (ZMod M)ˣ) :
    Function.Injective (chi M ↑u) := by
  intro x y he
  have n : chi M ↑u y ≠ 0 := by
    intro e
    simpa [e] using norm_chi (u : ZMod M) y
  have h : chi M ↑u (x-y)=1 := by
    apply mul_right_cancel₀ n
    rw [← chi_add_right,sub_add_cancel,he,one_mul]
  have kill := (chi_eq_one_iff _ _).mp h
  exact sub_eq_zero.mp (u.isUnit.mul_right_eq_zero.mp kill)

theorem solve :
    ∀ (N M D c : ℕ) [NeZero N] [NeZero M], M=24*D → 0<D →
    ∀ E : Finset (ZMod N), (∀ x∈E, x.val%D=c) →
    (∀ x∈E, ∀ y∈E, x.val%M=y.val%M → x=y) →
    ∃ A : Finset (ZMod N), A⊆E ∧ A.card ≤ 12 ∧
      ∀ u : (ZMod M)ˣ, (∑ x ∈ A, chi M ↑u (x.val:ZMod M)) =
        ∑ x ∈ E, chi M ↑u (x.val:ZMod M) := by
  classical
  intro N M D c _ _ eq dp E hc inj
  let L := 12*D
  have dl : D ∣ L := dvd_mul_left _ _
  have pl : 0 < L := by unfold L; positivity
  let f := fun x : ZMod N => x.val%L
  let solo := fun x => ∀ y ∈ E, f x=f y → x=y
  let A := E.filter solo
  let B := E.filter fun x => ¬solo x
  have bound : A.card ≤ 12 := by
    rw [← card_range 12]
    apply card_le_card_of_injOn (fun x => f x / D)
    · intro x _
      exact mem_range.mpr ((Nat.div_lt_iff_lt_mul dp).mpr (Nat.mod_lt _ pl))
    · intro x hx y hy he
      obtain ⟨xe,xx⟩ := mem_filter.mp hx
      have ye := (mem_filter.mp hy).1
      apply xx y ye
      have same : f x % D = f y % D := by
        unfold f
        rw [Nat.mod_mod_of_dvd _ dl, Nat.mod_mod_of_dvd _ dl,hc x xe,hc y ye]
      exact (Nat.mod_add_div (f x) D).symm.trans
        ((congrArg₂ (·+·) same (congrArg (D*·) he)).trans (Nat.mod_add_div (f y) D))
  refine ⟨A,filter_subset _ _,bound,?_⟩
  intro u
  let F := fun x : ZMod N => chi M ↑u (x.val:ZMod M)
  have unique : ∀ x∈E, ∀ y∈E, F x=F y → x=y := by
    intro x hx y hy he
    exact inj x hx y hy ((ZMod.natCast_eq_natCast_iff _ _ _).mp (faithful u he))
  have neg : ∀ x∈E, ∀ y∈E, f x=f y → x≠y → F x= -F y := by
    intro x hx y hy ff ne
    have tw : (2*x.val:ℕ) ≡ 2*y.val [MOD M] := by
      change 2*x.val%M=2*y.val%M
      have em : M = 2*L := by unfold L; omega
      rw [em,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left]
      exact congrArg (2*·) ff
    have e : (x.val:ZMod M)+(x.val:ZMod M)=(y.val:ZMod M)+(y.val:ZMod M) := by
      simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,two_mul] using
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr tw
    have h : F x ^ 2 = F y ^ 2 := by
      unfold F
      rw [sq,sq,←chi_add_right,←chi_add_right,e]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_left (fun h => ne (unique x hx y hy h))
  have pair : ∀ x ∈ B, ∃ y∈B, F x= -F y ∧ y≠x := by
    intro x hx
    obtain ⟨xe,n⟩ := mem_filter.mp hx
    unfold solo at n
    push Not at n
    obtain ⟨y,ye,ff,ne⟩ := n
    exact ⟨y,mem_filter.mpr ⟨ye,fun sy => ne.symm (sy x xe ff.symm)⟩,
      neg x xe y ye ff ne,ne.symm⟩
  choose g gm gn gg using pair
  have zero : ∑ x∈B, F x=0 := by
    refine sum_involution g (fun x hx => by rw [gn x hx, neg_add_cancel])
      (fun x hx _ => gg x hx) gm ?_
    intro x hx
    exact unique _ (mem_filter.mp (gm _ (gm x hx))).1 x (mem_filter.mp hx).1
      ((gn x hx).trans (congrArg Neg.neg (gn _ (gm x hx))) |>.trans (neg_neg _)).symm
  have result := sum_filter_add_sum_filter_not E solo F
  change (∑ x∈A, F x) + (∑ x∈B, F x) = _ at result
  rw [zero,add_zero] at result
  exact result

end LinearAntipodal

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := LinearAntipodal.solve
