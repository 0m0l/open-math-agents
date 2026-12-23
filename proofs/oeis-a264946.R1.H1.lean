import OMAReductions.R_oeis_a264946_R1
import Mathlib

/-!
# The balanced three-color array decomposition

Problem: oeis-a264946.R1.H1. Credit: @vincentkoc.

R. H. Hardin contributed OEIS A264946. Sudharsan Rajendiran formalized the OMA
statement. Manuel Kauers and Christoph Koutschan conjectured the recurrence,
and Václav Kotešovec conjectured the asymptotic.

The generating-function decomposition follows @minimumnz's written proof and
exact certificate for these arrays.
https://github.com/minimumnz/open-math-agents/tree/027f384acf764fb4f94c5388b337c9395c3e4c1b/research/balanced-color-arrays
See also Olivier Roland and Codex's independent recurrence certificate and the
earlier asymptotic proof by Dawson Metzger-Fleetwood, documented in
https://github.com/lefttosolve2/open-math-agents/issues/111367

The row-major first-appearance rule gives exactly one member of each color orbit.
On the torus xyz=1 the balanced-array count is the constant term of the cube of
the row enumerator. Its factored denominator gives two substitutions in the
series with coefficients (3m)!/(m!)³. We derive the three branch generating
functions, lift the required coefficients to integers and check the two differential
operators by exact polynomial arithmetic.

For the second operator, each pair of coefficient lists gives the numerator of
a successive Euler derivative after clearing the denominator. The proof checks
all adjacent pairs and both final weighted sums. It evaluates each polynomial
identity at 2^400 and proves that the sum of the absolute coefficients of the
difference is strictly smaller than that radix. Successive division by the
radix then proves the identity coefficient by coefficient.
-/

/-! ## Color orbits and canonical arrays -/

namespace ArrayDecomposition
open OMA.S_oeis_a264946
abbrev Board (n : ℕ) := Fin 3 → Fin n → Fin 3
def Balanced {n : ℕ} (v : Board n) := ∀ c : Fin 3,
  (Finset.univ.filter (fun p : Fin 3 × Fin n => v p.1 p.2 = c)).card = n
def Proper {n : ℕ} (v : Board n) := ∀ (i : Fin 3) (j l : Fin n), (l:ℕ)=j+1 → v i j ≠ v i l
def Raw {n : ℕ} (v : Board n) := Balanced v ∧ Proper v

theorem prefix_iff (m : ℕ) (v : Board (m+2)) :
    Good (m+2) v ↔ Raw v ∧ v 0 0=0 ∧ v 0 1=1 := by
  have hj : ((1:Fin (m+2)):ℕ) = 1 := Fin.val_one m
  constructor
  · rintro ⟨hb,hp,hs⟩
    have hz : v 0 0=0 := by
      by_contra h
      have hpos : (0:Fin 3)<v 0 0 := Fin.pos_iff_ne_zero.mpr h
      obtain ⟨k,l,hl,_⟩ := hs 0 0 0 hpos
      rcases hl with hk|⟨_,hl⟩ <;> simp at *
    have hne : v 0 0 ≠ v 0 1 := hp 0 0 1 (by simp)
    rw [hz] at hne
    have ho : v 0 1=1 := by
      by_contra h
      have hv : (1:Fin 3)<v 0 1 := by omega
      obtain ⟨k,l,hl,he⟩ := hs 0 1 1 hv
      rcases hl with hk|⟨rfl,hl⟩
      · exact (Fin.not_lt_zero _ hk).elim
      · have hl0 : l=0 := by
          apply Fin.ext
          change l.val = 0
          change l.val < (1:Fin (m+2)).val at hl
          rw [hj] at hl
          omega
        subst l
        rw [hz] at he
        exact (by decide : (0:Fin 3) ≠ 1) he
    exact ⟨⟨hb,hp⟩,hz,ho⟩
  · rintro ⟨⟨hb,hp⟩,hz,ho⟩
    refine ⟨hb,hp,?_⟩
    intro i j c hc
    have hb0 : Before 0 0 i j := by
      by_cases hi : i=0
      · subst i
        exact Or.inr ⟨rfl,Fin.pos_iff_ne_zero.mpr (fun h => by subst j; rw [hz] at hc; exact Fin.not_lt_zero _ hc)⟩
      · exact Or.inl (Fin.pos_iff_ne_zero.mpr hi)
    by_cases hc0 : c=0
    · exact ⟨0,0,hb0,hz.trans hc0.symm⟩
    · have hc1 : c=1 := by omega
      refine ⟨0,1,?_,ho.trans hc1.symm⟩
      by_cases hi : i=0
      · subst i
        refine Or.inr ⟨rfl,?_⟩
        by_contra! h
        have hj0 : j ≠ 0 := by rintro rfl; rw [hz] at hc; exact Fin.not_lt_zero _ hc
        have hje : j=1 := by apply Fin.ext; change j.val ≤ (1:Fin (m+2)).val at h; rw [hj] at h; rw [hj]; have := Fin.pos_iff_ne_zero.mpr hj0; omega
        subst j; rw [ho,hc1] at hc; exact lt_irrefl _ hc
      · exact Or.inl (Fin.pos_iff_ne_zero.mpr hi)

def relabel {n : ℕ} (σ : Equiv.Perm (Fin 3)) (v : Board n) : Board n :=
  fun i j => σ (v i j)

lemma relabel_raw {n : ℕ} (σ : Equiv.Perm (Fin 3)) {v : Board n} (h : Raw v) :
    Raw (relabel σ v) := by
  refine ⟨?_,fun i j l hlj he => h.2 i j l hlj (σ.injective he)⟩
  intro c
  have hs : (Finset.univ.filter (fun p : Fin 3 × Fin n => relabel σ v p.1 p.2 = c)) =
      Finset.univ.filter (fun p : Fin 3 × Fin n => v p.1 p.2=σ.symm c) := by
    ext p; simp only [Finset.mem_filter,Finset.mem_univ,true_and,relabel,← Equiv.eq_symm_apply]
  rw [hs]; exact h.1 _

lemma perm_pair : ∀ x y : Fin 3, x≠y → ∃! σ : Equiv.Perm (Fin 3), σ 0=x ∧ σ 1=y := by
  unfold ExistsUnique
  decide

noncomputable def colorPerm {x y : Fin 3} (h : x≠y) : Equiv.Perm (Fin 3) := (perm_pair x y h).exists.choose

lemma colorPerm_spec {x y : Fin 3} (h : x≠y) : colorPerm h 0=x ∧ colorPerm h 1=y :=
  (perm_pair x y h).exists.choose_spec

noncomputable def pairPerm {m : ℕ} (v : {v : Board (m+2) // Raw v}) : Equiv.Perm (Fin 3) :=
  colorPerm (v.property.2 0 0 1 (by simp))

lemma pairPerm_spec {m : ℕ} (v : {v : Board (m+2) // Raw v}) :
    pairPerm v 0=v.val 0 0 ∧ pairPerm v 1=v.val 0 1 := colorPerm_spec _

noncomputable def labelledEquiv (m : ℕ) :
    {v : Board (m+2) // Raw v} ≃ Equiv.Perm (Fin 3) × {v : Board (m+2) // Good (m+2) v} where
  toFun v := (pairPerm v, ⟨relabel (pairPerm v).symm v.val, (prefix_iff _ _).2
    ⟨relabel_raw _ v.property, by simpa [relabel] using congrArg (pairPerm v).symm (pairPerm_spec v).1.symm,
      by simpa [relabel] using congrArg (pairPerm v).symm (pairPerm_spec v).2.symm⟩⟩)
  invFun p := ⟨relabel p.1 p.2.val,relabel_raw _ ((prefix_iff _ _).1 p.2.property).1⟩
  left_inv v := by apply Subtype.ext; funext i j; exact (pairPerm v).apply_symm_apply _
  right_inv := by
    rintro ⟨σ,⟨v,hv⟩⟩
    let w : {v : Board (m+2) // Raw v} := ⟨relabel σ v,relabel_raw σ ((prefix_iff _ _).1 hv).1⟩
    have hpre := ((prefix_iff m v).1 hv).2
    have hσ : pairPerm w = σ := by
      have hu := perm_pair (w.val 0 0) (w.val 0 1) (w.property.2 0 0 1 (by simp))
      apply hu.unique (pairPerm_spec w)
      exact ⟨by simp [w,relabel,hpre.1],by simp [w,relabel,hpre.2]⟩
    apply Prod.ext hσ
    apply Subtype.ext
    funext i j
    change (pairPerm w).symm (σ (v i j)) = v i j
    rw [hσ,σ.symm_apply_apply]

open Classical in
theorem labelled_count (m : ℕ) :
    (Finset.univ.filter (fun v : Board (m+2) => Raw v)).card = 6 * a (m+2) := by
  classical
  have h := Fintype.card_congr (labelledEquiv m)
  simp only [Fintype.card_prod,Fintype.card_perm,Fintype.card_fin,Fintype.card_subtype] at h
  norm_num [a,Nat.factorial] at h ⊢
  exact h
end ArrayDecomposition

/-! ## Row enumerators and the balanced coefficient -/

namespace ArrayDecomposition
open OMA.S_oeis_a264946 MvPolynomial
abbrev ColorMon := Fin 3 →₀ ℕ
abbrev Poly := MvPolynomial (Fin 3) ℤ
def RowProper {n : ℕ} (w : Fin n → Fin 3) := ∀ j l : Fin n, (l:ℕ)=j+1 → w j ≠ w l
noncomputable def goodRows (n : ℕ) := open Classical in Finset.univ.filter (RowProper (n:=n))
noncomputable def hist {n : ℕ} (w : Fin n → Fin 3) : ColorMon := ∑ j, Finsupp.single (w j) 1
noncomputable def diagonal (n : ℕ) : ColorMon := Finsupp.equivFunOnFinite.symm (fun _ => n)
noncomputable def rowPoly (n : ℕ) : Poly := ∑ w ∈ goodRows n, monomial (hist w) 1
noncomputable def boards (n : ℕ) : Finset (Board n) := Fintype.piFinset (fun _ : Fin 3 => goodRows n)

theorem row_cube (n : ℕ) : rowPoly n ^ 3 =
    ∑ v ∈ boards n, monomial (∑ i, hist (v i)) 1 := by
  classical
  rw [← show (∏ _ : Fin 3, rowPoly n) = rowPoly n^3 by simp]
  unfold rowPoly boards
  rw [Finset.prod_univ_sum]
  simp_rw [monomial_sum_one]

lemma diag_iff {n : ℕ} (v : Board n) : (∑ i, hist (v i)) = diagonal n ↔ Balanced v := by
  classical
  have hc (c : Fin 3) : (∑ i, hist (v i)) c =
      (Finset.univ.filter (fun p : Fin 3 × Fin n => v p.1 p.2=c)).card := by
    calc
      _ = ∑ p : Fin 3 × Fin n, if v p.1 p.2=c then (1:ℕ) else 0 := by
        rw [Fintype.sum_prod_type]
        simp only [Finsupp.finsetSum_apply,hist,Finsupp.single_apply]
      _ = _ := by simp
  constructor
  · intro h c
    rw [← hc,h]
    rfl
  · intro h; ext c; rw [hc,h c]; rfl

lemma coeff_cube (n : ℕ) :
    coeff (diagonal n) (rowPoly n^3) =
    (open Classical in ((Finset.univ.filter (fun v : Board n => Raw v)).card : ℤ)) := by
  classical
  rw [row_cube,coeff_sum]
  simp_rw [coeff_monomial]
  simp_rw [diag_iff]
  rw [Finset.sum_boole]
  congr 1
  apply congrArg Finset.card
  ext v
  simp only [boards,Fintype.mem_piFinset,Finset.mem_filter,Finset.mem_univ,true_and,goodRows,Raw,Proper,RowProper]
  change (Proper v ∧ Balanced v) ↔ v ∈ Finset.univ.filter (fun w : Board n => Raw w)
  constructor
  · exact fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.2,h.1⟩
  · intro h
    exact ⟨(Finset.mem_filter.mp h).2.2,(Finset.mem_filter.mp h).2.1⟩

theorem coeff_original (m : ℕ) : coeff (diagonal (m+2)) (rowPoly (m+2)^3) = 6*(a (m+2):ℤ) := by
  rw [coeff_cube,labelled_count]
  push_cast
  rfl
end ArrayDecomposition

/-! ## The proper-word recurrence -/

namespace ArrayDecomposition
open MvPolynomial
def frontOK {n : ℕ} (c : Option (Fin 3)) (w : Fin n → Fin 3) : Prop :=
  ∀ j : Fin n, j.val=0 → c ≠ some (w j)
noncomputable def after (n : ℕ) (c : Option (Fin 3)) : Poly := open Classical in
  ∑ w : Fin n → Fin 3, if RowProper w ∧ frontOK c w then monomial (hist w) 1 else 0

lemma front_cons {n : ℕ} (c : Option (Fin 3)) (a : Fin 3) (w : Fin n → Fin 3) :
    frontOK c (Fin.cons a w) ↔ c ≠ some a := by
  constructor
  · intro h; simpa using h 0 rfl
  · intro h j hj; have hj' : j=0 := Fin.ext hj; subst j; simpa using h

lemma proper_cons {n : ℕ} (a : Fin 3) (w : Fin n → Fin 3) :
    RowProper (Fin.cons a w) ↔ RowProper w ∧ frontOK (some a) w := by
  constructor
  · intro h
    constructor
    · intro j l hj
      simpa using h j.succ l.succ (by simp [Fin.val_succ,hj])
    · intro j hj
      have hne := h 0 j.succ (by simp [Fin.val_succ,hj])
      simpa using hne
  · rintro ⟨hw,hfront⟩
    intro j l
    refine Fin.cases ?_ (fun i => ?_) j <;> refine Fin.cases ?_ (fun k => ?_) l
    · simp
    · intro hk
      simpa using hfront k (by simp [Fin.val_succ] at hk; omega)
    · simp
    · intro hk
      simpa using hw i k (by simp [Fin.val_succ] at hk; omega)

lemma hist_cons {n : ℕ} (a : Fin 3) (w : Fin n → Fin 3) :
    hist (Fin.cons a w) = Finsupp.single a 1 + hist w := by
  unfold hist
  rw [Fin.sum_univ_succ]
  simp

lemma row_none (n : ℕ) : rowPoly n = after n none := by
  classical
  unfold rowPoly goodRows after
  rw [Finset.sum_filter]
  simp [frontOK]

lemma after_cons (n : ℕ) (c : Option (Fin 3)) : after (n+1) c =
    ∑ a : Fin 3, if c=some a then 0 else X a * after n (some a) := by
  classical
  unfold after
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin 3)).sum_comp]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : c=some a
  · simp [ha,Fin.consEquiv,front_cons]
  · rw [if_neg ha,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    change (if RowProper (Fin.cons a w) ∧ frontOK c (Fin.cons a w) then monomial (hist (Fin.cons a w)) (1:ℤ) else 0) =
      X a * (if RowProper w ∧ frontOK (some a) w then monomial (hist w) (1:ℤ) else 0)
    by_cases h : RowProper w ∧ frontOK (some a) w
    · rw [if_pos ⟨(proper_cons _ _).2 h,(front_cons _ _ _).2 ha⟩,if_pos h,hist_cons]
      change monomial (Finsupp.single a 1+hist w) (1:ℤ) = monomial (Finsupp.single a 1) 1 * monomial (hist w) 1
      rw [monomial_mul,one_mul]
    · rw [if_neg (fun hh => h ((proper_cons _ _).1 hh.1)),if_neg h,mul_zero]

noncomputable def u := (X (0:Fin 3) : Poly) + X 1 + X 2
noncomputable def v := (X (0:Fin 3) : Poly)*X 1 + X 1*X 2 + X 0*X 2
noncomputable def xyz := (X (0:Fin 3) : Poly)*X 1*X 2

set_option maxHeartbeats 800000 in
theorem row_recurrence (n : ℕ) : rowPoly (n+4) = v*rowPoly (n+2)+2*xyz*rowPoly (n+1) := by
  simp only [row_none]
  simp only [after_cons,Fin.sum_univ_three]
  simp [Fin.ext_iff,v,xyz]
  ring
end ArrayDecomposition

/-! ## Initial row polynomials -/

namespace ArrayDecomposition
open OMA.S_oeis_a264946 MvPolynomial
private instance goodOneDec : DecidablePred (Good 1) := fun w => by unfold Good Before; infer_instance
private instance rawOneDec : DecidablePred (fun w : Board 1 => Raw w) := fun w => by unfold Raw Proper Balanced; infer_instance

theorem a_one : a 1=1 := by
  unfold a
  rw [@Finset.filter_congr_decidable _ _ _ _ goodOneDec]
  decide

theorem cube_one : coeff (diagonal 1) (rowPoly 1^3) = 6*(a 1:ℤ) := by
  rw [coeff_cube,a_one]
  rw [@Finset.filter_congr_decidable _ _ _ _ rawOneDec]
  decide

lemma coeff_count (n : ℕ) (hn : 0<n) : coeff (diagonal n) (rowPoly n^3)=6*(a n:ℤ) := by
  rcases n with _|n
  · omega
  rcases n with _|n
  · exact cube_one
  · exact coeff_original n

lemma after_nil (c : Option (Fin 3)) : after 0 c=1 := by
  classical
  simp [after,RowProper,frontOK,hist]
lemma row_one : rowPoly 1=u := by
  rw [row_none,show (1:ℕ)=0+1 from rfl,after_cons]
  simp [Fin.sum_univ_three,after_nil,u]
lemma row_two : rowPoly 2=2*v := by
  simp only [row_none,show (2:ℕ)=0+1+1 from rfl,after_cons,Fin.sum_univ_three]
  simp [Fin.ext_iff,after_nil,v]
  ring
lemma row_three : rowPoly 3=u*v+3*xyz := by
  simp only [row_none,show (3:ℕ)=0+1+1+1 from rfl,after_cons,Fin.sum_univ_three]
  simp [Fin.ext_iff,after_nil,u,v,xyz]
  ring
end ArrayDecomposition

/-! ## A degree-ten characteristic polynomial for the cube -/

namespace ArrayDecomposition
open OMA.S_oeis_a264946 MvPolynomial
noncomputable def q : ℕ → Poly
  | 0 => 3
  | n+1 => 2*rowPoly (n+1)
theorem q_rec (n : ℕ) : q (n+3) = v*q (n+1)+2*xyz*q n := by
  cases n with
  | zero => change 2*rowPoly 3 = v*(2*rowPoly 1)+2*xyz*3; rw [row_one,row_three]; ring
  | succ m => simp only [q,row_recurrence]; ring
theorem q_diag (n : ℕ) (hn : 0<n) : coeff (diagonal n) ((q n)^3)=48*(a n:ℤ) := by
  cases n with
  | zero => omega
  | succ m =>
    simp only [q,mul_pow]
    rw [show ((2:Poly)^3) = C (8:ℤ) by norm_num,coeff_C_mul,coeff_count _ hn]
    ring

section Algebra
variable {R : Type*} [CommRing R]

def kernelCoeff (V W : R) (j : Fin 11) : R := ![1,-2*W,-2*V^3,-24*W^3,48*W^4 - 8*V^3*W^2 + V^6,-40*V^3*W^3 + 2*V^6*W,192*W^6 + 32*V^3*W^4 - 4*V^6*W^2,-384*W^7 + 160*V^3*W^5 - 8*V^6*W^3,64*V^3*W^6,-512*W^9 + 128*V^3*W^7,1024*W^10] j

theorem factored_kernel (V W t : R) : (∑ j : Fin 11, kernelCoeff V W j * t^(j:ℕ)) =
    (1-2*W*t)*((1-2*W*t)^3-V^3*t^2)*
      ((1+2*W*t+4*W^2*t^2)^3-V^3*t^2*(1+2*W*t)^2) := by
  simp [Fin.sum_univ_succ,kernelCoeff]
  ring

def sol (V W a b c : R) : ℕ → R
  | 0 => a
  | 1 => b
  | 2 => c
  | n+3 => V* sol V W a b c (n+1)+2*W*sol V W a b c n

set_option maxHeartbeats 3000000 in
theorem cubed_certificate (V W a b c : R) :
    (∑ j : Fin 11, kernelCoeff V W j * sol V W a b c (10-(j:ℕ))^3) = 0 := by
  simp [Fin.sum_univ_succ,kernelCoeff,sol]
  ring
end Algebra

theorem q_shift (n k : ℕ) : q (n+k) = sol v xyz (q n) (q (n+1)) (q (n+2)) k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [sol]
    | 1 => simp [sol]
    | 2 => simp [sol]
    | k+3 =>
      rw [show n+(k+3)=(n+k)+3 by omega,q_rec,show n+k+1=n+(k+1) by omega,ih (k+1) (by omega),ih k (by omega)]
      rw [sol]

theorem q_cube_rec (n : ℕ) : (∑ j : Fin 11, kernelCoeff v xyz j * q (n+(10-(j:ℕ)))^3)=0 := by
  calc
    _ = ∑ j : Fin 11, kernelCoeff v xyz j * sol v xyz (q n) (q (n+1)) (q (n+2)) (10-(j:ℕ))^3 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [q_shift n (10-(j:ℕ))]
    _ = 0 := cubed_certificate ..

end ArrayDecomposition

/-! ## Complementary color histograms -/

namespace ArrayDecomposition
open MvPolynomial
noncomputable def missing (c : Fin 3) : ColorMon := diagonal 1 - Finsupp.single c 1

lemma missing_apply (c i : Fin 3) : missing c i = if c=i then 0 else 1 := by
  change 1-(Finsupp.single c (1:ℕ)) i = _
  simp only [Finsupp.single_apply]
  split <;> decide

lemma hist_apply {n : ℕ} (w : Fin n → Fin 3) (c : Fin 3) :
    hist w c=(Finset.univ.filter (fun j => w j=c)).card := by
  simp only [hist,Finsupp.finsetSum_apply,Finsupp.single_apply]
  simp

lemma hist_le {n : ℕ} (w : Fin n → Fin 3) (c : Fin 3) : hist w c ≤ n := by
  rw [hist_apply]
  simpa using Finset.card_filter_le (s := (Finset.univ : Finset (Fin n))) (p := fun j => w j=c)

lemma complement_hist {n : ℕ} (w : Fin n → Fin 3) : (∑ j, missing (w j)) = diagonal n - hist w := by
  ext c
  change _ = n - hist w c
  rw [hist_apply]
  simp only [Finsupp.finsetSum_apply,missing_apply]
  have eq : (∑ j : Fin n, if w j=c then (0:ℕ) else 1) +
      (∑ j : Fin n, if w j=c then (1:ℕ) else 0)=n := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : Fin n, (1:ℕ) := by
        apply Finset.sum_congr rfl; intro j _; split <;> simp_all
      _ = _ := by simp
  simpa using (show (∑ j : Fin n, if w j=c then (0:ℕ) else 1) =
      n - (∑ j : Fin n, if w j=c then (1:ℕ) else 0) by omega)

lemma v_missing : v = ∑ i : Fin 3, (monomial (missing i) 1 : Poly) := by
  have h0 : missing 0=Finsupp.single 1 1+Finsupp.single 2 1 := by
    ext i; fin_cases i <;> simp [Fin.ext_iff,missing_apply]
  have h1 : missing 1=Finsupp.single 0 1+Finsupp.single 2 1 := by
    ext i; fin_cases i <;> simp [Fin.ext_iff,missing_apply]
  have h2 : missing 2=Finsupp.single 0 1+Finsupp.single 1 1 := by
    ext i; fin_cases i <;> simp [Fin.ext_iff,missing_apply]
  simp only [Fin.sum_univ_three,h0,h1,h2,v,X,monomial_mul,one_mul]
  abel

lemma missing_inj {n : ℕ} (d : ColorMon) (hd : ∀ i,d i≤n) (w : Fin n → Fin 3) :
    diagonal n - hist w = diagonal n - d ↔ hist w=d := by
  constructor
  · intro h; ext i
    have he := DFunLike.congr_fun h i
    change n-hist w i = n-d i at he
    have h1 := hist_le w i
    have h2 := hd i
    omega
  · rintro rfl; rfl

theorem coeff_v_pow (j : ℕ) (d : ColorMon) (hd : ∀ i,d i ≤ j) :
    coeff (diagonal j-d) (v^j) = coeff d (u^j) := by
  classical
  rw [v_missing,show u=∑ i : Fin 3, (X i : Poly) by simp [Fin.sum_univ_three,u]]
  simp only [Fintype.sum_pow,coeff_sum]
  apply Finset.sum_congr rfl
  intro w _
  change coeff _ (∏ i, monomial (missing (w i)) 1) = coeff _ (∏ i, monomial (Finsupp.single (w i) 1) 1)
  rw [← monomial_sum_one,← monomial_sum_one,complement_hist]
  change coeff _ (monomial _ 1) = coeff d (monomial (hist w) 1)
  simp only [coeff_monomial,missing_inj _ hd]

end ArrayDecomposition

/-! ## Central coefficients as multinomial sums -/

namespace ArrayDecomposition
open MvPolynomial

theorem hist_sum {n : ℕ} (w : Fin n → Fin 3) : (∑ c : Fin 3, hist w c)=n := by
  simp only [hist,Finsupp.finsetSum_apply,Finsupp.single_apply]
  rw [Finset.sum_comm]
  simp

lemma u_pow_words (i : ℕ) : u^i = ∑ w : Fin i → Fin 3, (monomial (hist w) 1 : Poly) := by
  rw [show u=∑ c : Fin 3, (X c : Poly) by simp [Fin.sum_univ_three,u],Fintype.sum_pow]
  apply Finset.sum_congr rfl
  intro w _
  exact (monomial_sum_one _ _).symm

lemma u_coeff {j : ℕ} (d : ColorMon) (hj : ∑ c : Fin 3, d c = j) :
    coeff d (u^j) = (Nat.multinomial Finset.univ d : ℕ) := by
  rw [show u=∑ c : Fin 3, (X c : Poly) by simp [Fin.sum_univ_three,u],coeff_sum_X_pow_of_fintype,
      Finsupp.sum_fintype _ _ (by simp),if_pos hj, Finsupp.multinomial_of_support_subset (Finset.subset_univ _)]

theorem mixed_moment (m i : ℕ) :
    coeff (diagonal (2*m+i)) (u^i*v^(3*m+i)) =
      ∑ w : Fin i → Fin 3, (Nat.multinomial Finset.univ (fun c => m+hist w c):ℤ) := by
  classical
  rw [u_pow_words,Finset.sum_mul,coeff_sum]
  apply Finset.sum_congr rfl
  intro w _
  let d := diagonal m + hist w
  have hdapp (c : Fin 3) : d c=m+hist w c := rfl
  have hd (c : Fin 3) : d c ≤ 3*m+i := by rw [hdapp]; have := hist_le w c; omega
  have he : diagonal (2*m+i)=hist w+(diagonal (3*m+i)-d) := by
    ext c
    change 2*m+i=hist w c+(3*m+i-(m+hist w c))
    have := hist_le w c; omega
  rw [he,coeff_monomial_mul,one_mul,coeff_v_pow _ _ hd,u_coeff d]
  · rfl
  · simp only [hdapp,Finset.sum_add_distrib,hist_sum]
    simp

theorem central_moment_factorial (m i : ℕ) (w : Fin i → Fin 3) :
    (∏ c : Fin 3,(m+hist w c).factorial)*Nat.multinomial Finset.univ (fun c => m+hist w c) =
      (3*m+i).factorial := by
  rw [Nat.multinomial_spec]
  congr 1
  simp only [Finset.sum_add_distrib,hist_sum]
  simp

end ArrayDecomposition

/-! ## Factorial ratios -/

namespace ArrayDecomposition
open MvPolynomial
def fac (m : ℕ) : ℚ := m.factorial
def rise (m : ℕ) : ℕ → ℚ
  | 0 => 1
  | k+1 => rise m k*(m+k+1)
lemma fac_pos (m : ℕ) : 0<fac m := by unfold fac; exact_mod_cast Nat.factorial_pos m
lemma rise_pos (m k : ℕ) : 0<rise m k := by
  induction k with
  | zero => norm_num [rise]
  | succ k ih => rw [rise]; positivity
lemma fac_add (m k : ℕ) : fac (m+k)=fac m*rise m k := by
  induction k with
  | zero => simp [rise]
  | succ k ih =>
    rw [← Nat.add_assoc,show fac (m+k+1)=((m+k+1:ℕ):ℚ)*fac (m+k) by simp [fac,Nat.factorial_succ],ih,rise]
    push_cast
    ring
def central (m : ℕ) : ℚ := fac (3*m)/(fac m)^3

lemma multinomial_ratio (m i : ℕ) (w : Fin i → Fin 3) :
    (Nat.multinomial Finset.univ (fun c => m+hist w c):ℚ) =
    (central m*rise (3*m) i) / (∏ c : Fin 3,rise m (hist w c)) := by
  have h : (∏ c : Fin 3,fac (m+hist w c))*(Nat.multinomial Finset.univ (fun c => m+hist w c):ℚ)=fac (3*m+i) := by
    unfold fac; exact_mod_cast central_moment_factorial m i w
  rw [Fin.prod_univ_three] at h ⊢
  simp only [fac_add m (hist w 0),fac_add m (hist w 1),fac_add m (hist w 2),fac_add (3*m) i] at h
  unfold central
  have hf := (fac_pos m).ne'
  have h0 := (rise_pos m (hist w 0)).ne'
  have h1 := (rise_pos m (hist w 1)).ne'
  have h2 := (rise_pos m (hist w 2)).ne'
  field_simp
  linear_combination h

noncomputable def M (i j : ℕ) : ℚ := ((coeff (diagonal ((i+2*j)/3)) (u^i*v^j) : ℤ) : ℚ)
noncomputable def shape {i : ℕ} (m : ℕ) (w : Fin i → Fin 3) : ℚ := (∏ c : Fin 3,rise m (hist w c))⁻¹

theorem M_formula (m i : ℕ) : M i (3*m+i) = central m*rise (3*m) i * ∑ w : Fin i → Fin 3,shape m w := by
  unfold M
  rw [show (i+2*(3*m+i))/3=2*m+i by omega,mixed_moment]
  push_cast
  simp only [multinomial_ratio,div_eq_mul_inv,Finset.mul_sum,shape]

lemma shape_sum_succ (n : ℕ) (f : (Fin (n+1) → Fin 3) → ℚ) :
    (∑ w, f w) = ∑ a : Fin 3, ∑ w : Fin n → Fin 3, f (Fin.cons a w) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin 3)).sum_comp,Fintype.sum_prod_type]
  rfl

lemma hist_empty (w : Fin 0 → Fin 3) : hist w=0 := by simp [hist]

theorem M_zero (m : ℕ) : M 0 (3*m) = central m := by
  simpa [shape,rise,hist_empty] using M_formula m 0

end ArrayDecomposition

/-! ## Four moments and one hypergeometric basis -/

namespace ArrayDecomposition
open MvPolynomial
lemma central_succ (m : ℕ) : central (m+1) =
    central m * ((3*m+1:ℚ)*(3*m+2)*(3*m+3))/(m+1)^3 := by
  unfold central
  rw [show 3*(m+1)=3*m+3 by omega,fac_add (3*m) 3,fac_add m 1]
  simp [rise]
  have hf := (fac_pos m).ne'
  field_simp
  ring

set_option maxRecDepth 4096 in
lemma shapes_one (m : ℕ) : (∑ w : Fin 1 → Fin 3, shape m w)=3/(m+1) := by
  rw [shape_sum_succ 0]
  simp [show (0:Fin 3)≠1 by decide,show (0:Fin 3)≠2 by decide,show (1:Fin 3)≠0 by decide,show (1:Fin 3)≠2 by decide,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide,Fin.sum_univ_three,Fin.prod_univ_three,shape,hist_cons,hist_empty,rise]
  ring

set_option maxRecDepth 4096 in
lemma shapes_two (m : ℕ) : (∑ w : Fin 2 → Fin 3, shape m w)=
    3/((m+1)*(m+2))+6/(m+1)^2 := by
  rw [shape_sum_succ 1]
  simp_rw [shape_sum_succ 0]
  simp [show (0:Fin 3)≠1 by decide,show (0:Fin 3)≠2 by decide,show (1:Fin 3)≠0 by decide,show (1:Fin 3)≠2 by decide,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide,Fin.sum_univ_three,Fin.prod_univ_three,shape,hist_cons,hist_empty,rise]
  field_simp
  ring

set_option maxRecDepth 4096 in
lemma shapes_three (m : ℕ) : (∑ w : Fin 3 → Fin 3, shape m w)=
    3/((m+1)*(m+2)*(m+3))+18/((m+1)^2*(m+2))+6/(m+1)^3 := by
  rw [shape_sum_succ 2]
  simp_rw [shape_sum_succ 1,shape_sum_succ 0]
  simp [show (0:Fin 3)≠1 by decide,show (0:Fin 3)≠2 by decide,show (1:Fin 3)≠0 by decide,show (1:Fin 3)≠2 by decide,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide,Fin.sum_univ_three,Fin.prod_univ_three,shape,hist_cons,hist_empty,rise]
  field_simp
  ring

theorem moment_one (m : ℕ) : M 1 (3*m+1) =
    (9+27*(m:ℚ))*central m - ((m:ℚ)+1)*central (m+1) := by
  rw [M_formula,shapes_one,central_succ]
  simp [rise]
  field_simp
  ring

theorem moment_two (m : ℕ) : M 2 (3*m+2) =
    (3+9/2*((m:ℚ)+1))*central (m+1) - ((m:ℚ)+2)/6*central (m+2) := by
  rw [M_formula,shapes_two,central_succ (m+1),central_succ m]
  simp [rise]
  field_simp
  ring

theorem moment_three_succ (m : ℕ) : M 3 (3*(m+1)) =
    (108/5+729/10*((m:ℚ)+1))*central (m+1) +
    (1/5-9/5*((m:ℚ)+2))*central (m+2) - ((m:ℚ)+3)/30*central (m+3) := by
  rw [show 3*(m+1)=3*m+3 by omega,M_formula,shapes_three,central_succ (m+2),central_succ (m+1),central_succ m]
  simp [rise]
  field_simp
  ring
end ArrayDecomposition

/-! ## The constant term on the torus -/

namespace ArrayDecomposition
open MvPolynomial
abbrev Tor := AddMonoidAlgebra ℤ (ℤ × ℤ)
def exponents : ColorMon →+ ℤ × ℤ where
  toFun d := ((d 0:ℤ)-d 2,(d 1:ℤ)-d 2)
  map_zero' := by simp
  map_add' d e := by ext <;> simp <;> ring
noncomputable def tor : Poly →+* Tor := AddMonoidAlgebra.mapDomainRingHom ℤ exponents
def ct (p : Tor) : ℤ := p.coeff 0
lemma exp_diag (n : ℕ) : exponents (diagonal n)=0 := by
  change ((n:ℤ)-n,(n:ℤ)-n)=0
  simp
lemma same_degree (d : ColorMon) : (∑ i ∈ d.support, d i) = ∑ i : Fin 3, d i :=
  Finsupp.sum_fintype d (fun _ v => v) (by simp)

theorem ct_homogeneous (a : Poly) (n : ℕ) (h : a.IsHomogeneous (3*n)) :
    ct (tor a) = coeff (diagonal n) a := by
  classical
  have hsel (d : ColorMon) (hs : d∈a.support) : exponents d=0 ↔ d=diagonal n := by
    refine ⟨fun he => ?_,fun e => e ▸ exp_diag n⟩
    have he0 := congrArg Prod.fst he
    have he1 := congrArg Prod.snd he
    change (d 0:ℤ)-d 2=0 at he0
    change (d 1:ℤ)-d 2=0 at he1
    have hh := h.degree_eq_sum_deg_support hs
    rw [same_degree,Fin.sum_univ_three] at hh
    ext i
    change d i=n
    fin_cases i <;> dsimp <;> omega
  let co := AddMonoidAlgebra.coeff (a : AddMonoidAlgebra ℤ ColorMon)
  change (Finsupp.mapDomain exponents co) 0 = co (diagonal n)
  rw [← exp_diag n,Finsupp.mapDomain_apply_eq_sum]
  have hs : (co.support.filter (fun d => exponents d=exponents (diagonal n))) =
      co.support.filter (fun d => d=diagonal n) := by
    apply Finset.filter_congr
    intro d hd
    simpa only [exp_diag] using hsel d hd
  rw [hs]
  by_cases hd : diagonal n ∈ co.support
  · simp [Finset.sum_filter,hd]
  · simp [Finset.sum_filter,hd,Finsupp.notMem_support_iff.mp hd]

theorem tor_xyz : tor xyz=1 := by
  have he : xyz=monomial (diagonal 1) (1:ℤ) := by
    unfold xyz X
    rw [monomial_mul, monomial_mul]; norm_num
    ext i
    fin_cases i <;> simp [Fin.ext_iff,diagonal]
  rw [he]
  change AddMonoidAlgebra.mapDomain exponents (AddMonoidAlgebra.single (diagonal 1) (1:ℤ))=1
  rw [AddMonoidAlgebra.mapDomain_single,exp_diag]
  rfl

lemma row_homogeneous (n : ℕ) : (rowPoly n).IsHomogeneous n := by
  unfold rowPoly
  apply IsHomogeneous.sum
  intro w _
  apply isHomogeneous_monomial
  rw [Finsupp.degree_apply,same_degree,hist_sum]

theorem ct_original (n : ℕ) (hn : 0<n) : ct ((tor (rowPoly n))^3)=6*(OMA.S_oeis_a264946.a n:ℤ) := by
  rw [← map_pow,ct_homogeneous _ n (by simpa [mul_comm] using (row_homogeneous n).pow 3),coeff_count _ hn]
end ArrayDecomposition

/-! ## The rational generating function before projection -/

namespace ArrayDecomposition

variable {R : Type*} [CommRing R]

def numCoeff (U V : R) (j : Fin 10) : R := ![27,-54 + 8*U^3,10*V^3 - 16*U^3,-432 - 128*V^3 + 216*U*V + 72*U^2*V^2 - 8*U^3*V^3,864 - 216*V^3 - 37*V^6 - 432*U*V + 192*U*V^4 + 48*U^2*V^2 - 128*U^3 - 16*U^3*V^3,-304*V^3 - 74*V^6 + 360*U*V^4 - 384*U^2*V^2 + 24*U^2*V^5 + 256*U^3 - 64*U^3*V^3,1728 + 176*V^3 - 44*V^6 - 1728*U*V - 48*U*V^4 + 576*U^2*V^2 + 48*U^2*V^5 - 128*U^3*V^3,-3456 - 864*V^3 - 88*V^6 + 3456*U*V + 672*U*V^4 - 1536*U^2*V^2 + 512*U^3,64*V^3 - 192*U*V^4 + 768*U^2*V^2 - 1024*U^3,-128*V^3] j

noncomputable def numerator (U V t : R) := ∑ j : Fin 10, numCoeff U V j*t^(j:ℕ)
def denom (V t : R) := (1-2*t)*((1-2*t)^3-V^3*t^2)*
  ((1+2*t+4*t^2)^3-V^3*t^2*(1+2*t)^2)
def rowSol (U V : R) := sol V 1 3 (2*U) (4*V)
noncomputable def cubeGF (U V : R) : PowerSeries R := PowerSeries.mk fun n => (rowSol U V n)^3

lemma sol_shift (V W a b c : R) (n k : ℕ) :
    sol V W a b c (n+k) = sol V W (sol V W a b c n) (sol V W a b c (n+1)) (sol V W a b c (n+2)) k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [sol]
    | 1 => simp [sol]
    | 2 => simp [sol]
    | k+3 =>
      rw [show n+(k+3)=(n+k)+3 by omega,sol,show n+k+1=n+(k+1) by omega,ih (k+1) (by omega),ih k (by omega)]
      rw [sol]

lemma cube_convolution (U V : R) (n : ℕ) :
    (∑ j : Fin 11, kernelCoeff V 1 j*rowSol U V (n+(10-(j:ℕ)))^3)=0 := by
  unfold rowSol
  calc
    _ = ∑ j : Fin 11, kernelCoeff V 1 j*
        sol V 1 (rowSol U V n) (rowSol U V (n+1)) (rowSol U V (n+2)) (10-(j:ℕ))^3 := by
      apply Finset.sum_congr rfl; intro j _
      rw [sol_shift V 1 3 (2*U) (4*V) n (10-(j:ℕ))]; rfl
    _ = 0 := cubed_certificate ..

open PowerSeries
lemma coeff_kernel (U V : R) (n : ℕ) :
    coeff n (denom (C V) X * cubeGF U V) =
    ∑ j : Fin 11, if (j:ℕ)≤n then kernelCoeff V 1 j * rowSol U V (n-(j:ℕ))^3 else 0 := by
  have hd : denom (C V) X = ∑ j : Fin 11, C (kernelCoeff V 1 j)*X^(j:ℕ) := by
    norm_num [denom,Fin.sum_univ_succ,kernelCoeff,map_ofNat]
    ring
  rw [hd,Finset.sum_mul,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_assoc,coeff_C_mul,coeff_X_pow_mul']
  simp only [cubeGF,coeff_mk]
  split <;> simp_all

set_option maxHeartbeats 2000000 in
theorem cube_gf_identity (U V : R) : denom (C V) X * cubeGF U V = numerator (C U) (C V) X := by
  ext n
  rw [coeff_kernel]
  have hc (j : Fin 10) : numCoeff (C U) (C V) j = C (numCoeff U V j) := by
    fin_cases j <;> norm_num [numCoeff,map_ofNat]
  unfold numerator
  rw [map_sum]
  simp_rw [hc,coeff_C_mul_X_pow]
  by_cases hn : n<10
  · interval_cases n <;> norm_num [Fin.sum_univ_succ,numCoeff,kernelCoeff,rowSol,sol] <;> ring
  · have H := cube_convolution U V (n-10)
    convert H using 1
    · apply Finset.sum_congr rfl
      intro j _
      rw [if_pos (by omega),show n-10+(10-(j:ℕ))=n-(j:ℕ) by omega]
    · exact Finset.sum_eq_zero fun j _ => if_neg (by omega)

end ArrayDecomposition

/-! ## Identities among the moment series -/

namespace ArrayDecomposition
open PowerSeries
abbrev QSeries := PowerSeries ℚ
noncomputable def F : QSeries := mk central
noncomputable def J : QSeries := mk fun m => (m:ℚ)*central m
noncomputable def H (i : ℕ) : QSeries := mk fun m => M i (3*m+i%3)
lemma moment_three (m : ℕ) : M 3 (3*m) =
    (108/5+729/10*(m:ℚ))*central m +
    (1/5-9/5*((m:ℚ)+1))*central (m+1) - ((m:ℚ)+2)/30*central (m+2) := by
  cases m with
  | succ m => rw [moment_three_succ]; push_cast; ring
  | zero =>
    have hu := u_coeff (diagonal 1) (j:=3) (by norm_num [Fin.sum_univ_three,diagonal])
    norm_num [M,central,fac,Nat.factorial,Nat.multinomial,Fin.prod_univ_three,Fin.sum_univ_three,diagonal] at hu ⊢
    exact_mod_cast hu
theorem H_zero : H 0=F := by ext n; simpa [H,F] using M_zero n
private lemma small_central : central 0=1 ∧ central 1=6 ∧ central 2=90 := by
  norm_num [central,fac,Nat.factorial]

theorem H_one : X^2 * H 1 = C 9*(X^2*F)+C 27*(X^2*J)-X^1*J := by
  ext n
  match n with
  | 0 | 1 => norm_num [coeff_X_pow_mul',F,J]
  | k+2 =>
    simp [coeff_X_pow_mul',H,F,J,moment_one]
    ring
theorem H_two : X^2 * H 2 = C 3*(X^1*F)+C (9/2)*(X^1*J)-C (1/6)*J-C 2*X := by
  ext n
  match n with
  | 0 | 1 => norm_num [coeff_X_pow_mul',F,J,small_central.1,small_central.2.1]
  | k+2 =>
    simp [coeff_X_pow_mul',H,F,J,moment_two]
    ring
theorem H_three : X^2 * H 3 = C (108/5)*(X^2*F)+C (1/5)*(X^1*F)+C (729/10)*(X^2*J)
      - C (9/5)*(X^1*J)-C (1/30)*J := by
  ext n
  match n with
  | 0 | 1 => norm_num [coeff_X_pow_mul',F,J,small_central.1,small_central.2.1]
  | k+2 =>
    simp [coeff_X_pow_mul',H,F,J,moment_three]
    ring
end ArrayDecomposition

/-! ## Projection to the original array count -/

namespace ArrayDecomposition
open PowerSeries
abbrev RTor := AddMonoidAlgebra ℚ (ℤ × ℤ)
noncomputable def castTor : Tor →+* RTor := AddMonoidAlgebra.mapRingHom _ (Int.castRingHom ℚ)
noncomputable def torQ : Poly →+* RTor := castTor.comp tor
noncomputable def e0 : RTor →ₗ[ℚ] ℚ where
  toFun f := f.coeff 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
lemma e0_tor (p : Poly) : e0 (torQ p)=(ct (tor p):ℚ) := rfl
lemma torQ_xyz : torQ xyz=1 := by simp [torQ,tor_xyz]
lemma torQ_q (n : ℕ) : torQ (q n)=rowSol (torQ u) (torQ v) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [q,rowSol,sol,map_ofNat]
    | 1 => simp [q,row_one,rowSol,sol,map_ofNat]
    | 2 => simp [q,row_two,rowSol,sol,map_ofNat]; ring
    | k+3 =>
      rw [q_rec,map_add,map_mul,map_mul,map_mul,torQ_xyz,ih (k+1) (by omega),ih k (by omega)]
      simp [rowSol,sol,map_ofNat]
noncomputable def project (f : PowerSeries RTor) : PowerSeries ℚ := mk fun n => e0 (coeff n f)
noncomputable def embed : PowerSeries ℚ →+* PowerSeries RTor := map (algebraMap ℚ RTor)
lemma project_add (f g : PowerSeries RTor) : project (f+g)=project f+project g := by
  ext n; simp [project]
lemma project_one : project 1=1 := by
  have ho : e0 1=1 := by change (Finsupp.single (0:ℤ×ℤ) (1:ℚ)) 0=1; simp
  ext n; by_cases hn : n=0 <;> simp [project,coeff_one,hn,ho]
lemma project_smul (s : PowerSeries ℚ) (f : PowerSeries RTor) : project (embed s*f)=s*project f := by
  ext n
  simp only [project,coeff_mk,coeff_mul,embed,coeff_map,map_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Algebra.smul_def,map_smul]
  rfl
lemma tor_moment (i m : ℕ) : e0 ((torQ u)^i*(torQ v)^(3*m+i%3)) = M i (3*m+i%3) := by
  rw [← map_pow,← map_pow,← map_mul,e0_tor]
  unfold M
  rw [ct_homogeneous]
  have hu : u.IsHomogeneous 1 := by
    unfold u; exact ((MvPolynomial.isHomogeneous_X _ _).add (MvPolynomial.isHomogeneous_X _ _)).add (MvPolynomial.isHomogeneous_X _ _)
  have hv : v.IsHomogeneous 2 := by
    unfold v; apply MvPolynomial.IsHomogeneous.add <;> first | apply MvPolynomial.IsHomogeneous.add | skip
    all_goals exact (MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _)
  convert (hu.pow i).mul (hv.pow (3*m+i%3)) using 1; omega
theorem project_count (n : ℕ) (hn : 0<n) :
    coeff n (project (cubeGF (torQ u) (torQ v)))=48*(OMA.S_oeis_a264946.a n:ℚ) := by
  simp only [project,cubeGF,coeff_mk,← torQ_q,← map_pow,e0_tor]
  cases n with
  | zero => omega
  | succ k =>
    simp only [q,mul_pow,map_mul,map_pow,map_ofNat]
    rw [show ((2:Tor)^3)=8 by norm_num,show (8:Tor)= (8:ℕ) • (1:Tor) by norm_num,
      smul_mul_assoc,one_mul]
    change (((8:ℕ) • ((tor (rowPoly (k+1)))^3).coeff 0:ℤ):ℚ)=_
    rw [show ((tor (rowPoly (k+1)))^3).coeff 0=6*(OMA.S_oeis_a264946.a (k+1):ℤ) from ct_original _ hn]
    rw [nsmul_eq_mul]
    push_cast
    ring
end ArrayDecomposition

/-! ## Polynomial numerators and the partial-fraction identity -/

namespace ArrayDecomposition
variable {R : Type*} [CommRing R]

def block0 (t : R) (i : Fin 4) : R := ![27 + -54*t^1 + -432*t^3 + 864*t^4 + 1728*t^6 + -3456*t^7,216*t^3 + -432*t^4 + -1728*t^6 + 3456*t^7,72*t^3 + 48*t^4 + -384*t^5 + 576*t^6 + -1536*t^7 + 768*t^8,8*t^1 + -16*t^2 + -128*t^4 + 256*t^5 + 512*t^7 + -1024*t^8] i
def block1 (t : R) (i : Fin 4) : R := ![10*t^2 + -128*t^3 + -216*t^4 + -304*t^5 + 176*t^6 + -864*t^7 + 64*t^8 + -128*t^9,192*t^4 + 360*t^5 + -48*t^6 + 672*t^7 + -192*t^8,24*t^5 + 48*t^6,-8*t^3 + -16*t^4 + -64*t^5 + -128*t^6] i
def block2 (t : R) (i : Fin 4) : R := ![-37*t^4 + -74*t^5 + -44*t^6 + -88*t^7,0,0,0] i
theorem split_num (U V t : R) : numerator U V t =
    ∑ i : Fin 4, U^(i:ℕ)*V^((i:ℕ)%3)*(block0 t i + block1 t i * V^3 + block2 t i*(V^3)^2) := by
  norm_num [numerator,numCoeff,block0,block1,block2,Fin.sum_univ_succ]
  ring

def common (d a b h s : R) := d*h*s^2*a*b*(b-h*a)
def flat (a b h P2 : R) := P2*a*b*(b-h*a)
def leftN (a b h s P0 P1 P2 : R) := h*b*(s^2*P0+a*s*P1+a^2*P2)
def rightN (a b h s P0 P1 P2 : R) := -a*(h^2*s^2*P0+b*h*s*P1+b^2*P2)

theorem fractions (d a b h s w P0 P1 P2 : R) :
    common d a b h s * (P0+P1*w+P2*w^2) =
    d * (flat a b h P2*(a-w*s)*(b-h*w*s) +
      leftN a b h s P0 P1 P2*a*(b-h*w*s) +
      rightN a b h s P0 P1 P2*b*(a-w*s)) := by
  unfold common flat leftN rightN; ring
end ArrayDecomposition

/-! ## Clearing the two denominator factors -/

namespace ArrayDecomposition
variable {R : Type*} [CommRing R]
def denD (t : R) := 1-2*t
def denA (t : R) := (1-2*t)^3
def denB (t : R) := (1+2*t+4*t^2)^3
def denH (t : R) := (1+2*t)^2
def scaleGF (t : R) := common (denD t) (denA t) (denB t) (denH t) (t^2)
def kl (t : R) (i : Fin 4) := leftN (denA t) (denB t) (denH t) (t^2) (block0 t i) (block1 t i) (block2 t i)
def kr (t : R) (i : Fin 4) := rightN (denA t) (denB t) (denH t) (t^2) (block0 t i) (block1 t i) (block2 t i)
def kf (t : R) (i : Fin 4) := flat (denA t) (denB t) (denH t) (block2 t i)

lemma eval_fraction (d a b h s w P0 P1 P2 p l r : R)
    (hl : (a-w*s)*l=a*p) (hr : (b-h*w*s)*r=b*p) :
    (d*(a-w*s)*(b-h*w*s))*(flat a b h P2*p+leftN a b h s P0 P1 P2*l+rightN a b h s P0 P1 P2*r)=
    common d a b h s*(p*(P0+P1*w+P2*w^2)) := by
  linear_combination d*(b-h*w*s)*leftN a b h s P0 P1 P2 * hl +
    d*(a-w*s)*rightN a b h s P0 P1 P2 * hr - p * fractions d a b h s w P0 P1 P2
lemma clear_argument (a w s z l p : R) (ha : a*z=s) (hl : (1-w*z)*l=p) :
    (a-w*s)*l=a*p := by rw [← ha]; linear_combination a*hl
theorem eval_blocks (t U V g : R) (l r : Fin 4 → R)
    (hg : denom V t*g=numerator U V t) (hu : IsUnit (denom V t))
    (hl : ∀ i, (denA t - V^3*t^2)*l i=denA t*(U^(i:ℕ)*V^((i:ℕ)%3)))
    (hr : ∀ i, (denB t - denH t*V^3*t^2)*r i=denB t*(U^(i:ℕ)*V^((i:ℕ)%3))) :
    scaleGF t*g = ∑ i : Fin 4, (kf t i*(U^(i:ℕ)*V^((i:ℕ)%3))+kl t i*l i+kr t i*r i) := by
  apply hu.mul_right_inj.mp
  rw [← mul_assoc,mul_comm (denom V t),mul_assoc,hg,split_num,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show denom V t=denD t*(denA t-V^3*t^2)*(denB t-denH t*V^3*t^2) by unfold denom denD denA denB denH; ring]
  exact (eval_fraction _ _ _ _ _ _ _ _ _ _ _ _ (hl i) (hr i)).symm

end ArrayDecomposition

/-! ## Constant terms after power-series substitution -/

namespace ArrayDecomposition
open PowerSeries
noncomputable def weight (i : ℕ) : RTor := (torQ u)^i*(torQ v)^(i%3)
noncomputable def W : RTor := (torQ v)^3

noncomputable def rawGeom {R : Type*} [CommRing R] (p w : R) : PowerSeries R := mk fun n => p*w^n
lemma geom_id {R : Type*} [CommRing R] (p w : R) :
    (1-C w*X)*rawGeom p w=C p := by
  ext n
  rw [sub_mul,one_mul,mul_assoc,map_sub,coeff_C_mul]
  cases n with
  | zero => simp [rawGeom]
  | succ n => simp [rawGeom,pow_succ]; ring
lemma subst_embed (z : QSeries) (hz : z.constantCoeff=0) : HasSubst (embed z) := by
  apply HasSubst.of_constantCoeff_zero'
  rw [← coeff_zero_eq_constantCoeff] at hz ⊢
  simp [embed,coeff_map,hz]

noncomputable def resolvent (p w : RTor) (z : QSeries) : PowerSeries RTor :=
  (rawGeom p w).subst (embed z)
private lemma subst_geom_id {R : Type*} [CommRing R] (p w : R) (z : PowerSeries R) (hz : HasSubst z) :
    (1-C w*z)*((rawGeom p w).subst z)=C p := by
  have he := congrArg (substAlgHom (R:=R) hz) (geom_id p w)
  simp only [map_mul,map_sub,map_one,coe_substAlgHom,subst_C,subst_X hz] at he
  exact he
lemma resolvent_id (p w : RTor) (z : QSeries) (hz : z.constantCoeff=0) :
    (1-C w*embed z)*resolvent p w z=C p := by
  exact subst_geom_id p w _ (subst_embed z hz)

theorem project_subst (f : PowerSeries RTor) (z : QSeries) (hz : z.constantCoeff=0) :
    project (f.subst (embed z))=(project f).subst z := by
  let g := e0.toAddMonoidHom
  have he := subst_embed z hz
  ext n
  simp only [project,coeff_mk,coeff_subst' he,coeff_subst' (HasSubst.of_constantCoeff_zero' hz)]
  rw [show (e0 : RTor → ℚ)=g from rfl,g.map_finsum (coeff_subst_finite' he f n)]
  apply finsum_congr
  intro k
  simp only [← map_pow,embed,coeff_map,smul_eq_mul]
  change e0 (coeff k f * algebraMap ℚ RTor (coeff n (z^k)))=_
  rw [mul_comm,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
  rfl

lemma project_raw (i : ℕ) : project (rawGeom (weight i) W)=H i := by
  ext n
  simp only [project,H,rawGeom,coeff_mk,weight,W]
  rw [mul_assoc,← pow_mul,← pow_add,show i%3+3*n=3*n+i%3 by omega,tor_moment]

theorem resolvent_moment (i : ℕ) (z : QSeries) (hz : z.constantCoeff=0) :
    project (resolvent (weight i) W z)=(H i).subst z := by
  rw [resolvent,project_subst _ _ hz,project_raw]
end ArrayDecomposition

/-! ## The two rational substitutions -/

namespace ArrayDecomposition
open PowerSeries

noncomputable def alpha : QSeries := X^2*(denA X)⁻¹
noncomputable def beta : QSeries := (denH X*X^2)*(denB X)⁻¹
noncomputable def G : QSeries := project (cubeGF (torQ u) (torQ v))
lemma alpha_const : alpha.constantCoeff=0 := by simp [alpha]
lemma beta_const : beta.constantCoeff=0 := by simp [beta]
lemma alpha_spec : denA X*alpha=X^2 := by
  unfold alpha
  rw [mul_left_comm,PowerSeries.mul_inv_cancel _ (by norm_num [denA]),mul_one]
lemma beta_spec : denB X*beta=denH X*X^2 := by
  unfold beta
  rw [mul_left_comm,PowerSeries.mul_inv_cancel _ (by norm_num [denB]),mul_one]

private lemma project_C (p : RTor) : project (C p)=C (e0 p) := by
  ext n; by_cases hn : n=0 <;> simp [project,coeff_C,hn]
lemma project_sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries RTor) :
    project (∑ i ∈ s, f i)=∑ i ∈ s, project (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext n; simp [project]
  | insert i s hi ih => simp only [Finset.sum_insert hi,project_add,ih]

lemma map_blocks {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (t : R) (i : Fin 4) :
    f (kf t i)=kf (f t) i ∧ f (kl t i)=kl (f t) i ∧ f (kr t i)=kr (f t) i := by
  fin_cases i <;> norm_num [kf,kl,kr,denA,denB,denH,block0,block1,block2,flat,leftN,rightN,map_ofNat]
private lemma embed_X : embed X=X := map_X _
lemma raw_blocks :
    embed (scaleGF X)*cubeGF (torQ u) (torQ v) =
      ∑ i : Fin 4, (embed (kf X i)*C (weight i)+embed (kl X i)*resolvent (weight i) W alpha+
      embed (kr X i)*resolvent (weight i) W beta) := by
  have hw (i : Fin 4) : C (weight i)=(C (torQ u))^(i:ℕ)*(C (torQ v))^((i:ℕ)%3) := by simp [weight]
  have hW : C W=C (torQ v)^3 := by simp [W]
  have heA : embed (denA X)=denA X := by simp [denA,embed,map_ofNat]
  have heB : embed (denB X)=denB X := by simp [denB,embed,map_ofNat]
  have heH : embed (denH X)=denH X := by simp [denH,embed,map_ofNat]
  have hEA := congrArg embed alpha_spec
  have hEB := congrArg embed beta_spec
  simp only [map_mul,map_pow,embed_X,heA,heB,heH] at hEA hEB
  have hs : embed (scaleGF X)=scaleGF X := by simp [scaleGF,common,denD,denA,denB,denH,embed,map_ofNat]
  rw [hs]
  simp_rw [(map_blocks embed X _).1,(map_blocks embed X _).2.1,(map_blocks embed X _).2.2,embed_X]
  simp_rw [hw]
  refine eval_blocks X (C (torQ u)) (C (torQ v)) _ (fun i => resolvent (weight i) W alpha)
    (fun i => resolvent (weight i) W beta) (cube_gf_identity (torQ u) (torQ v)) ?_ ?_ ?_
  · apply isUnit_iff_constantCoeff.mpr
    simp [denom]
  · intro i
    rw [← hw,← hW]
    exact clear_argument _ _ _ _ _ _ hEA (resolvent_id _ _ _ alpha_const)
  · intro i
    rw [← hw,← hW,show denH X * C W * X^2=C W*(denH X*X^2) by ring]
    exact clear_argument _ _ _ _ _ _ hEB (resolvent_id _ _ _ beta_const)
theorem array_blocks : scaleGF X*G =
      ∑ i : Fin 4, (kf X i*C (e0 (weight i))+kl X i*(H i).subst alpha+
        kr X i*(H i).subst beta) := by
  have h := congrArg project raw_blocks
  simpa only [project_smul,project_sum,project_add,project_C,resolvent_moment _ _ alpha_const,
    resolvent_moment _ _ beta_const,G] using h
end ArrayDecomposition

/-! ## Evaluation of the four moment series -/

namespace ArrayDecomposition
open PowerSeries
section Pullback
noncomputable def ev (z : QSeries) (hz : z.constantCoeff=0) : QSeries →+* QSeries :=
  (substAlgHom (R:=ℚ) (HasSubst.of_constantCoeff_zero' hz)).toRingHom
lemma ev_apply (z : QSeries) (hz : z.constantCoeff=0) (f : QSeries) : ev z hz f=f.subst z := by
  change (substAlgHom (R:=ℚ) (HasSubst.of_constantCoeff_zero' hz)) f = _
  rw [coe_substAlgHom]
@[simp] lemma ev_X (z : QSeries) (hz : z.constantCoeff=0) : ev z hz X=z := by rw [ev_apply,subst_X (HasSubst.of_constantCoeff_zero' hz)]
@[simp] lemma ev_C (z : QSeries) (hz : z.constantCoeff=0) (q : ℚ) : ev z hz (C q)=C q := by rw [ev_apply,subst_C]; rfl
end Pullback

def momentPoly {R : Type*} [CommRing R] (i : Fin 4) (z f j : R) : R :=
  ![30*z^2*f,270*z^2*f+(810*z^2-30*z)*j,90*z*f+(135*z-5)*j-60*z,
     (648*z^2+6*z)*f+(2187*z^2-54*z-1)*j] i

lemma moment_polynomial (i : Fin 4) :
    30*(X^2*H i)=momentPoly i X F J := by
  fin_cases i
  · simp [H_zero,momentPoly]; ring
  · simp [H_one,momentPoly,map_ofNat]; ring
  · change 30*(X^2*H 2)=90*X*F+(135*X-5)*J-60*X
    rw [H_two]
    simp only [map_ofNat]
    have r1 : 2*(C (9/2):QSeries)=9 := by
      simpa only [map_mul,map_ofNat,map_one] using congrArg (C : ℚ →+* QSeries) (show (2:ℚ)*(9/2)=9 by norm_num)
    have r2 : 6*(C (1/6):QSeries)=1 := by
      simpa only [map_mul,map_ofNat,map_one] using congrArg (C : ℚ →+* QSeries) (show (6:ℚ)*(1/6)=1 by norm_num)
    linear_combination 15*(X^1*J)*r1 - 5*J*r2
  · change 30*(X^2*H 3)=(648*X^2+6*X)*F+(2187*X^2-54*X-1)*J
    rw [H_three]
    have r1 : 5*(C (108/5):QSeries)=108 := by
      simpa only [map_mul,map_ofNat,map_one] using congrArg (C : ℚ →+* QSeries) (show (5:ℚ)*(108/5)=108 by norm_num)
    have r2 : 5*(C (1/5):QSeries)=1 := by
      simpa only [map_mul,map_ofNat,map_one] using congrArg (C : ℚ →+* QSeries) (show (5:ℚ)*(1/5)=1 by norm_num)
    have r3 : 10*(C (729/10):QSeries)=729 := by
      simpa only [map_mul,map_ofNat,map_one] using congrArg (C : ℚ →+* QSeries) (show (10:ℚ)*(729/10)=729 by norm_num)
    have r4 : 5*(C (9/5):QSeries)=9 := by
      simpa only [map_mul,map_ofNat,map_one] using congrArg (C : ℚ →+* QSeries) (show (5:ℚ)*(9/5)=9 by norm_num)
    have r5 : 30*(C (1/30):QSeries)=1 := by
      simpa only [map_mul,map_ofNat,map_one] using congrArg (C : ℚ →+* QSeries) (show (30:ℚ)*(1/30)=1 by norm_num)
    linear_combination 6*(X^2*F)*r1 + 6*X*F*r2 + 3*(X^2*J)*r3 - 6*X*J*r4 - J*r5
lemma moment_ev (i : Fin 4) (z : QSeries) (hz : z.constantCoeff=0) :
    30*(z^2*(H i).subst z)=momentPoly i z (F.subst z) (J.subst z) := by
  have h := congrArg (ev z hz) (moment_polynomial i)
  fin_cases i <;> simpa [momentPoly,map_ofNat,ev_X,← ev_apply z hz] using h
end ArrayDecomposition

/-! ## Collecting the coefficients of the two branches -/

namespace ArrayDecomposition
variable {R : Type*} [CommRing R]
def homogen (i : Fin 4) (a s f j : R) : R :=
  ![30*s^2*f,270*s^2*f+(810*s^2-30*s*a)*j,
     90*s*a*f+(135*s*a-5*a^2)*j-60*s*a,
     (648*s^2+6*s*a)*f+(2187*s^2-54*s*a-a^2)*j] i
def normGF (t : R) := 30*(denH t)^2*t^4*scaleGF t
def extracted (t f j g k : R) : R :=
  30*(denH t)^2*t^4*kf t 0 +
    ∑ i : Fin 4, (kl t i*(denH t)^2*homogen i (denA t) (t^2) f j +
       kr t i*homogen i (denB t) (denH t*t^2) g k)
def rnum (t : R) := 15*(44*t^2-48*t+37)
def rden (t : R) := (2*t-1)*(2*t+1)
def bden (t : R) := (1-2*t)^2
def bnum (t f j : R) := 6*t^2*(10*t^3-114*t^2+120*t+1)*f+
    (8*t-1)*(46*t^4-374*t^3+330*t^2+22*t+1)*j
def cden (t : R) := (2*t+1)^3*(1+2*t+4*t^2)^2
def cnum (t g k : R) := (2*t-1)*(4*t+1)^2*
    (-18*t^2*(2*t+1)^2*(10*t^3-6*t^2+12*t+1)*g +
    3*(96*t^8-1088*t^7-704*t^6-984*t^5-1090*t^4-406*t^3-54*t^2-2*t+1)*k)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem extracted_polynomial (t f j g k : R) :
    15*t^3*extracted t f j g k*rden t*bden t*cden t =
    normGF t*(t^3*rnum t*bden t*cden t+bnum t f j*rden t*cden t+cnum t g k*rden t*bden t) := by
  norm_num [extracted,Fin.sum_univ_succ,kf,kl,kr,flat,leftN,rightN,block0,block1,block2,homogen,
    denD,denA,denB,denH,scaleGF,common,normGF,rden,rnum,bden,bnum,cden,cnum]
  ring
end ArrayDecomposition

/-! ## The exact generating-function decomposition -/

namespace ArrayDecomposition
open PowerSeries
lemma moment_scaled (i : Fin 4) (a s z : QSeries) (ha : a*z=s) (hz : z.constantCoeff=0) :
    30*s^2*(H i).subst z=homogen i a s (F.subst z) (J.subst z) := by
  rw [← ha]
  calc
    _ = a^2*(30*(z^2*(H i).subst z)) := by ring
    _ = _ := by
      rw [moment_ev i z hz]
      fin_cases i <;> norm_num [homogen,momentPoly] <;> ring

lemma moment_flat (i : Fin 4) :
    kf (X:QSeries) i * C (e0 (weight i))=if i=0 then kf X 0 else 0 := by
  have he : e0 1=1 := by change (Finsupp.single (0:ℤ×ℤ) (1:ℚ)) 0=1; simp
  fin_cases i <;> norm_num [kf,flat,block2,weight,he]
theorem evaluated : normGF X*G=extracted X (F.subst alpha) (J.subst alpha) (F.subst beta) (J.subst beta) := by
  unfold normGF extracted
  rw [mul_assoc, array_blocks,Finset.mul_sum]
  have hi (i : Fin 4) : (30*denH X^2*X^4:QSeries)*(kf X i*C (e0 (weight i))+kl X i*(H i).subst alpha+
      kr X i*(H i).subst beta) =
      30*denH X^2*X^4*(if i=0 then kf X 0 else 0) +
      (kl X i*(denH X)^2*homogen i (denA X) (X^2) (F.subst alpha) (J.subst alpha)+
      kr X i*homogen i (denB X) (denH X*X^2) (F.subst beta) (J.subst beta)) := by
    rw [moment_flat,← moment_scaled i _ _ _ alpha_spec alpha_const,← moment_scaled i _ _ _ beta_spec beta_const]
    ring
  simp_rw [hi]
  rw [Finset.sum_add_distrib]
  simp [mul_ite]

noncomputable def Rgf : QSeries := rnum X*(rden X)⁻¹
noncomputable def Bgf : QSeries := bnum X (F.subst alpha) (J.subst alpha)*(bden X)⁻¹
noncomputable def Cgf : QSeries := cnum X (F.subst beta) (J.subst beta)*(cden X)⁻¹
lemma r_spec : rden X*Rgf=rnum X := by
  unfold Rgf; rw [mul_left_comm,PowerSeries.mul_inv_cancel _ (by norm_num [rden]),mul_one]
lemma b_spec : bden X*Bgf=bnum X (F.subst alpha) (J.subst alpha) := by
  unfold Bgf; rw [mul_left_comm,PowerSeries.mul_inv_cancel _ (by norm_num [bden]),mul_one]
lemma c_spec : cden X*Cgf=cnum X (F.subst beta) (J.subst beta) := by
  unfold Cgf; rw [mul_left_comm,PowerSeries.mul_inv_cancel _ (by norm_num [cden]),mul_one]
lemma norm_ne : normGF (X:QSeries)≠0 := by
  have nz (s : QSeries) (h : s.constantCoeff≠0) : s≠0 := fun e => h (by simp [e])
  have hx : (X:QSeries)≠0 := X_ne_zero
  have hd : denB (X:QSeries)-denH X*denA X =
      X*(8+32*X+40*X^2+80*X^3+128*X^4+64*X^5) := by unfold denB denH denA; ring
  unfold normGF scaleGF common
  rw [hd]
  have nh : denH (X:QSeries)≠0 := nz _ (by norm_num [denH,map_ofNat])
  have na : denA (X:QSeries)≠0 := nz _ (by norm_num [denA,map_ofNat])
  have nb : denB (X:QSeries)≠0 := nz _ (by norm_num [denB,map_ofNat])
  have nd : denD (X:QSeries)≠0 := nz _ (by norm_num [denD,map_ofNat])
  have nc : (8+32*X+40*X^2+80*X^3+128*X^4+64*X^5:QSeries)≠0 := nz _ (by norm_num [map_ofNat])
  simp [hx,nh,na,nb,nd,nc]
  exact nz _ (by norm_num [map_ofNat])
theorem gf_decomposition : 15*X^3*G=X^3*Rgf+Bgf+Cgf := by
  have hp := extracted_polynomial (X:QSeries) (F.subst alpha) (J.subst alpha) (F.subst beta) (J.subst beta)
  rw [← evaluated,← r_spec,← b_spec,← c_spec] at hp
  have hd : (rden (X:QSeries)*bden X*cden X)≠0 := fun h => by
    have := congrArg constantCoeff h
    norm_num [rden,bden,cden] at this
  apply mul_right_cancel₀ hd
  apply mul_left_cancel₀ norm_ne
  linear_combination hp
end ArrayDecomposition

/-! ## Integer witnesses for the three branches -/

namespace ArrayDecomposition
open PowerSeries
abbrev ISeries := PowerSeries ℤ
noncomputable def toQ : ISeries →+* QSeries := map (Int.castRingHom ℚ)
noncomputable def zc (n : ℕ) : ℤ :=
  MvPolynomial.coeff (diagonal ((0+2*(3*n))/3)) (u^0*v^(3*n))
lemma zc_cast (n : ℕ) : (zc n:ℚ)=central n := M_zero n
noncomputable def Fi : ISeries := mk zc
noncomputable def Ji : ISeries := mk fun n => (n:ℤ)*zc n
lemma Fi_map : toQ Fi=F := by ext n; simpa [toQ,Fi,F] using zc_cast n
lemma Ji_map : toQ Ji=J := by ext n; simp [toQ,Ji,J,zc_cast]
noncomputable def zi : ISeries := X^2*invOfUnit (denA X) 1
lemma zi_zero : zi.constantCoeff=0 := by simp [zi]
lemma zi_map : toQ zi=alpha := by
  have h : denA X*zi=X^2 := by
    unfold zi; rw [mul_left_comm,mul_invOfUnit _ _ (by norm_num [denA]),mul_one]
  have h' := congrArg toQ h
  have ha : denA (X:QSeries) ≠ 0 := fun e => by
    have := congrArg constantCoeff e; norm_num [denA,map_ofNat] at this
  apply mul_left_cancel₀ ha
  rw [alpha_spec]
  simpa [toQ,denA,map_ofNat] using h'
noncomputable def Ri : ISeries := rnum X*invOfUnit (rden X) (-1)
noncomputable def Bi : ISeries := bnum X (Fi.subst zi) (Ji.subst zi)*invOfUnit (bden X) 1
lemma Ri_map : toQ Ri=Rgf := by
  have h : rden X*Ri=rnum X := by
    unfold Ri; rw [mul_left_comm,mul_invOfUnit _ _ (by norm_num [rden]),mul_one]
  have h' := congrArg toQ h
  have ha : rden (X:QSeries)≠0 := fun e => by
    have := congrArg constantCoeff e; norm_num [rden,map_ofNat] at this
  apply mul_left_cancel₀ ha
  rw [r_spec]
  simpa [toQ,rden,rnum,map_ofNat] using h'
lemma Bi_map : toQ Bi=Bgf := by
  have h : bden X*Bi=bnum X (Fi.subst zi) (Ji.subst zi) := by
    unfold Bi; rw [mul_left_comm,mul_invOfUnit _ _ (by norm_num [bden]),mul_one]
  have h' := congrArg toQ h
  have ha : bden (X:QSeries)≠0 := fun e => by
    have := congrArg constantCoeff e; norm_num [bden,map_ofNat] at this
  have he (f : ISeries) : toQ (f.subst zi)=(toQ f).subst alpha := by
    rw [← zi_map]; exact map_subst (HasSubst.of_constantCoeff_zero' zi_zero) f
  apply mul_left_cancel₀ ha
  rw [b_spec]
  simpa only [bden,bnum,map_mul,map_sub,map_add,map_pow,map_neg,map_one,map_ofNat,
    show toQ X=X from map_X _,he,Fi_map,Ji_map] using h'
noncomputable def rSeq (n : ℕ) : ℤ := coeff n Ri
noncomputable def bSeq (n : ℕ) : ℤ := coeff (n+3) Bi
noncomputable def cSeq (n : ℕ) : ℤ := 720*(OMA.S_oeis_a264946.a n:ℤ)-rSeq n-bSeq n
lemma rSeq_cast (n : ℕ) : (rSeq n:ℚ)=coeff n Rgf := by
  rw [← Ri_map]; rfl
lemma bSeq_cast (n : ℕ) : (bSeq n:ℚ)=coeff (n+3) Bgf := by
  rw [← Bi_map]; rfl
theorem cSeq_cast (n : ℕ) (hn : 0<n) : (cSeq n:ℚ)=coeff (n+3) Cgf := by
  have h := congrArg (coeff (n+3)) gf_decomposition
  rw [mul_assoc,show (15:QSeries)=C 15 by simp only [map_ofNat],coeff_C_mul,coeff_X_pow_mul',map_add,map_add,coeff_X_pow_mul'] at h
  simp only [Nat.le_add_left,Nat.add_sub_cancel,if_true,G,project_count _ hn] at h
  unfold cSeq
  push_cast
  rw [rSeq_cast,bSeq_cast]
  linarith
end ArrayDecomposition

/-! ## The two dominant-branch initial values -/

namespace ArrayDecomposition
open PowerSeries
private def apx {R : Type*} [CommRing R] (t : R) := t^2+6*t^3+24*t^4+80*t^5
private def bp0 {R : Type*} [CommRing R] (t : R) := 600*t^3+7560*t^5
private def fhead {R : Type*} [CommRing R] (t : R) := 1+6*t+90*t^2
private def jhead {R : Type*} [CommRing R] (t : R) := 6*t+180*t^2

lemma alpha_trunc {R : Type*} [CommRing R] (t : R) (h : t^6=0) :
    denA t*apx t=t^2 := by
  unfold denA apx
  linear_combination -((240+t*(-768+t*(640+t*0))))*h
lemma bnum_trunc {R : Type*} [CommRing R] (t : R) (h : t^6=0) :
    bden t*bp0 t=bnum t (fhead (apx t)) (jhead (apx t)) := by
  unfold bden bp0 bnum fhead jhead apx
  linear_combination ((-41760+t*(-293832+t*(-4262640+t*(-25322232+t*(-169461600+t*(-545798880+t*(-1255749120+t*(-1660631040+t*(3618662400+t*(-458496000+t*0)))))))))))*h

private lemma taylor_heads :
    (∃ r : QSeries, F-fhead X=X^3*r) ∧ (∃ r : QSeries, J-jhead X=X^3*r) := by
  change (X^3 ∣ F-fhead X) ∧ (X^3 ∣ J-jhead X)
  have hF : fhead (X:QSeries)=1+C 6*X+C 90*X^2 := by simp only [fhead,map_ofNat]
  have hJ : jhead (X:QSeries)=C 6*X+C 180*X^2 := by simp only [jhead,map_ofNat]
  constructor <;> apply X_pow_dvd_iff.mpr <;> intro n hn <;> interval_cases n <;>
    norm_num [F,J,hF,hJ,central,fac,Nat.factorial,coeff_C_mul,coeff_X_pow,coeff_X,coeff_one]
lemma b_trunc_dvd : (X:QSeries)^6 ∣ Bgf-bp0 X := by
  let I : Ideal QSeries := Ideal.span {((X:QSeries)^6)}
  let m := Ideal.Quotient.mk I
  let t := m X
  have ht : t^6=0 := by
    rw [show t^6=m (X^6) from (map_pow m _ _).symm,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp)
  have unitDen (s : QSeries) (h : IsUnit s.constantCoeff) : IsUnit (m s) :=
    (isUnit_iff_constantCoeff.mpr h).map m
  have ma : m (denA X)=denA t := by simp [denA,t,map_ofNat]
  have mb : m (bden X)=bden t := by simp [bden,t,map_ofNat]
  have hA : m alpha=apx t := by
    apply (unitDen (denA X) (by norm_num [denA,map_ofNat])).mul_right_inj.mp
    rw [← map_mul,alpha_spec,map_pow,ma,alpha_trunc t ht]
  have ht3 : (m alpha)^3=0 := by
    simp only [alpha,map_mul,map_pow,mul_pow,← pow_mul]
    change t^6*_=0
    rw [ht,zero_mul]
  obtain ⟨⟨rf,hf⟩,⟨rj,hj⟩⟩ := taylor_heads
  have f0 := congrArg (m.comp (ev alpha alpha_const)) hf
  have j0 := congrArg (m.comp (ev alpha alpha_const)) hj
  simp only [RingHom.comp_apply,fhead,jhead,map_sub,map_add,map_mul,map_pow,map_one,map_ofNat,ev_X,ht3,zero_mul,sub_eq_zero] at f0 j0
  have eq : m Bgf=m (bp0 X) := by
    apply (unitDen (bden X) (by norm_num [bden,map_ofNat])).mul_right_inj.mp
    rw [← map_mul,b_spec]
    simp only [bnum,bp0,mb,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat,← ev_apply alpha alpha_const,f0,j0,hA]
    exact (bnum_trunc t ht).symm
  exact Ideal.mem_span_singleton.mp ((Ideal.Quotient.mk_eq_mk_iff_sub_mem Bgf (bp0 X)).mp eq)
theorem branch_seeds : bSeq 1=0 ∧ bSeq 2=7560 := by
  have h := X_pow_dvd_iff.mp b_trunc_dvd
  have e1 := h 4 (by decide)
  have e2 := h 5 (by decide)
  have hb : bp0 (X:QSeries)=C 600*X^3+C 7560*X^5 := by simp only [bp0,map_ofNat]
  norm_num [hb,coeff_C_mul,coeff_X_pow] at e1 e2
  constructor
  · exact_mod_cast (show (bSeq 1:ℚ)=0 by rw [bSeq_cast]; exact e1)
  · exact_mod_cast (show (bSeq 2:ℚ)=7560 by rw [bSeq_cast]; linarith)
end ArrayDecomposition

/-! ## The differential equation for the factorial series -/

namespace ArrayDecomposition
open PowerSeries
noncomputable def euler (f : QSeries) := X*(derivative ℚ f)
lemma coeff_euler (f : QSeries) (n : ℕ) : coeff n (euler f)=(n:ℚ)*coeff n f := by
  cases n with
  | zero => simp [euler]
  | succ n => simp [euler,coeff_succ_X_mul,coeff_derivative,mul_comm]
lemma euler_F : euler F=J := by ext n; simp [coeff_euler,F,J]
lemma F_ode : (1-27*X)*derivative ℚ J=27*J+6*F := by
  have h (m : ℕ) : (((m:ℚ)+1)^2)*central (m+1)=(27*(m:ℚ)^2+27*m+6)*central m := by
    rw [central_succ]; field_simp; ring
  ext n
  rw [sub_mul,one_mul,mul_assoc,map_sub,map_add]
  simp only [show (27:QSeries)=C 27 by norm_num [map_ofNat],show (6:QSeries)=C 6 by norm_num [map_ofNat],coeff_C_mul,
    coeff_derivative,F,J,coeff_mk,Nat.cast_succ]
  cases n with
  | zero => norm_num [F,J,central,fac,Nat.factorial]
  | succ k =>
    rw [coeff_succ_X_mul,coeff_derivative]
    simp only [coeff_mk,Nat.cast_succ]
    have hh := h (k+1)
    push_cast at hh ⊢
    linear_combination hh
lemma pull_F (z : QSeries) (hz : z.constantCoeff=0) :
    z*euler (F.subst z)=euler z*J.subst z := by
  have h := congrArg (ev z hz) euler_F
  simp only [euler,map_mul,ev_apply,subst_X (HasSubst.of_constantCoeff_zero' hz)] at h
  unfold euler
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' hz)]
  linear_combination X * derivative ℚ z * h
lemma pull_J (z : QSeries) (hz : z.constantCoeff=0) :
    (1-27*z)*euler (J.subst z)=euler z*(27*J.subst z+6*F.subst z) := by
  have h := congrArg (ev z hz) F_ode
  simp only [map_mul,map_add,map_sub,map_one,map_ofNat,ev_apply,subst_X (HasSubst.of_constantCoeff_zero' hz)] at h
  unfold euler
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' hz)]
  linear_combination X*derivative ℚ z * h
end ArrayDecomposition

/-! ## The two pulled-back differential systems -/

namespace ArrayDecomposition
open PowerSeries
lemma euler_mul (a b : QSeries) : euler (a*b)=euler a*b+a*euler b := by
  simp [euler,Derivation.leibniz,smul_eq_mul]; ring
lemma cleared_system (a s z : QSeries) (hz : z.constantCoeff=0) (ha : a*z=s) :
    let w := a*euler s-s*euler a
    let d := a*s*(a-27*s)
    d*euler (F.subst z)=(a-27*s)*w*J.subst z ∧
      d*euler (J.subst z)=s*w*(27*J.subst z+6*F.subst z) := by
  dsimp only
  rw [← ha,euler_mul]
  constructor
  · linear_combination a^2*(a-27*(a*z))*pull_F z hz
  · linear_combination a^3*z*pull_J z hz

def da {R : Type*} [CommRing R] (t : R) := (1-2*t)*(1+t)*(1-8*t)
def pa {R : Type*} [CommRing R] (t : R) := 2*(1+t)^2*(1-8*t)
def qa {R : Type*} [CommRing R] (t : R) := 2*t^2
def db {R : Type*} [CommRing R] (t : R) := (1+2*t)*(1+2*t+4*t^2)*(1+t)*(1-2*t)*(1+4*t)
def pb {R : Type*} [CommRing R] (t : R) := 2*((1+t)*(1-2*t)*(1+4*t))^2
def qb {R : Type*} [CommRing R] (t : R) := 2*t^2*(1+2*t)^2
def System (d p q f j : QSeries) : Prop := d*euler f=p*j ∧ d*euler j=q*(27*j+6*f)

private lemma der_two : derivative ℚ (2:QSeries)=0 := (derivative ℚ).map_natCast 2
private lemma der_four : derivative ℚ (4:QSeries)=0 := (derivative ℚ).map_natCast 4
theorem alpha_system : System (da X) (pa X) (qa X) (F.subst alpha) (J.subst alpha) := by
  let k : QSeries := (1-2*X)^2*X^2*(1+X)
  have hn : k≠0 := by
    have nz (s : QSeries) (h : s.constantCoeff≠0) : s≠0 := fun e => h (by simp [e])
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (nz _ (by norm_num [map_ofNat]))) (pow_ne_zero _ X_ne_zero)) (nz _ (by simp))
  have h := cleared_system _ _ _ alpha_const alpha_spec
  dsimp only at h
  simp [denA,euler,Derivation.leibniz_pow,Derivation.leibniz,smul_eq_mul,nsmul_eq_mul,der_two] at h
  constructor
  all_goals apply mul_left_cancel₀ hn; dsimp [k,da,pa,qa,euler]
  · linear_combination h.1
  · linear_combination h.2

theorem beta_system : System (db X) (pb X) (qb X) (F.subst beta) (J.subst beta) := by
  let k : QSeries := (1+2*X+4*X^2)^2*(1+2*X)*X^2*((1+X)*(1-2*X)*(1+4*X))
  have hn : k≠0 := by
    have nz (s : QSeries) (h : s.constantCoeff≠0) : s≠0 := fun e => h (by simp [e])
    dsimp only [k]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (nz _ (by norm_num [map_ofNat]))) (nz _ (by simp))) (pow_ne_zero _ X_ne_zero))
       (mul_ne_zero (mul_ne_zero (nz _ (by simp)) (nz _ (by simp))) (nz _ (by simp)))
  have h := cleared_system _ _ _ beta_const beta_spec
  dsimp only at h
  simp [denB,denH,euler,Derivation.leibniz_pow,Derivation.leibniz,smul_eq_mul,nsmul_eq_mul,der_two,der_four] at h
  constructor
  all_goals apply mul_left_cancel₀ hn; dsimp [k,db,pb,qb,euler]
  · linear_combination h.1
  · linear_combination h.2
end ArrayDecomposition

/-! ## Integer polynomials and their Euler derivatives -/

namespace ArrayDecomposition
namespace Cert
abbrev ZP := List ℤ
def val {R : Type*} [CommRing R] (t : R) : ZP → R
  | [] => 0
  | a::p => (a:R)+t*val t p
def add : ZP → ZP → ZP
  | [],q => q
  | p,[] => p
  | a::p,b::q => (a+b)::add p q
def scale (a : ℤ) : ZP → ZP := List.map (a*·)
def mul : ZP → ZP → ZP
  | [],_ => []
  | a::p,q => add (scale a q) (0::mul p q)
def power (p : ZP) : ℕ → ZP
  | 0 => [1]
  | n+1 => mul (power p n) p
def diff : ZP → ZP
  | [] => []
  | _::p => 0::add p (diff p)
section
variable {R : Type*} [CommRing R] (t : R)
lemma val_add (p q : ZP) : val t (add p q)=val t p+val t q := by
  induction p generalizing q with
  | nil => simp [add,val]
  | cons a p ih => cases q <;> simp [add,val,ih]; ring
lemma val_scale (a : ℤ) (p : ZP) : val t (scale a p)=a*val t p := by
  induction p with
  | nil => simp [scale,val]
  | cons b p ih => change ((a*b:ℤ):R)+t*val t (scale a p)=_; rw [val,ih,Int.cast_mul]; ring
lemma val_mul (p q : ZP) : val t (mul p q)=val t p*val t q := by
  induction p with
  | nil => simp [mul,val]
  | cons a p ih => rw [mul,val_add,val_scale,val,val,ih]; push_cast; ring
lemma val_power (p : ZP) (n : ℕ) : val t (power p n)=(val t p)^n := by
  induction n with
  | zero => simp [power,val]
  | succ n ih => simp [power,val_mul,ih,pow_succ]
end
open PowerSeries
noncomputable abbrev eval (p : ZP) : QSeries := val X p
lemma val_diff (p : ZP) : eval (diff p)=euler (eval p) := by
  induction p with
  | nil => simp [diff,eval,val,euler]
  | cons a p ih =>
    simp only [eval,diff,val,val_add,Int.cast_zero,zero_add] at ih ⊢
    rw [ih]
    simp [euler,Derivation.leibniz,smul_eq_mul,Derivation.map_intCast]
    ring
end Cert
end ArrayDecomposition

/-! ## Soundness of the differential-operator certificate -/

namespace ArrayDecomposition.Cert
open PowerSeries
structure Params where
  den : ZP
  d : ZP
  p : ZP
  q : ZP
  a : ZP
  b : ZP
deriving Repr
abbrev Pair := ZP × ZP
def l (c : Params) := mul c.den c.d
def advanceRow (c : Params) (n : ℕ) (v : Pair) : Pair :=
  let off := add (mul c.d (diff c.den)) (scale n (diff (l c)))
  (add (add (mul (l c) (diff v.1)) (scale (-1) (mul off v.1))) (scale 6 (mul c.den (mul c.q v.2))),
   add (add (mul (l c) (diff v.2)) (scale (-1) (mul off v.2))) (mul c.den (add (mul c.p v.1) (scale 27 (mul c.q v.2)))))
def contract (c : Params) : List ZP → ℕ → Pair → Pair
  | [],_,_ => ([],[])
  | o::os,n,v =>
    let h := mul o (power (l c) (os.length+1))
    let w := contract c os (n+1) (advanceRow c n v)
    (add (mul h v.1) w.1,add (mul h v.2) w.2)
noncomputable def applyO : List ZP → QSeries → QSeries
  | [],_ => 0
  | o::os,y => eval o*y+applyO os (euler y)
private lemma weight_diff (den d : QSeries) (n : ℕ) :
    (den*d)*euler (den*(den*d)^n)=(d*euler den+(n:QSeries)*euler (den*d))*(den*(den*d)^n) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [pow_succ,← mul_assoc,euler_mul,Nat.cast_succ]
    linear_combination (den*d)*ih
lemma advance_sound (c : Params) (f j y : QSeries) (n : ℕ) (v : Pair)
    (hs : System (eval c.d) (eval c.p) (eval c.q) f j)
    (hv : eval c.den*(eval (l c))^n*y=eval v.1*f+eval v.2*j) :
    eval c.den*(eval (l c))^(n+1)*euler y =
    eval (advanceRow c n v).1*f+eval (advanceRow c n v).2*j := by
  have lw := weight_diff (eval c.den) (eval c.d) n
  have hl : eval (l c)=eval c.den*eval c.d := val_mul _ _ _
  rw [← hl] at lw
  have he := congrArg euler hv
  have eadd (x z : QSeries) : euler (x+z)=euler x+euler z := by simp [euler,mul_add]
  simp only [eadd,euler_mul (eval c.den * eval (l c)^n) y,euler_mul (eval v.1) f,euler_mul (eval v.2) j] at he
  simp only [advanceRow,eval,val_add,val_mul,val_scale,Int.cast_neg,Int.cast_one,Int.cast_natCast,Int.cast_ofNat]
  change _=(eval (l c)*eval (diff v.1)+(-1:QSeries)*((eval c.d*eval (diff c.den)+(n:QSeries)*eval (diff (l c)))*eval v.1)+
    6*(eval c.den*(eval c.q*eval v.2)))*f+
    (eval (l c)*eval (diff v.2)+(-1:QSeries)*((eval c.d*eval (diff c.den)+(n:QSeries)*eval (diff (l c)))*eval v.2)+
    eval c.den*(eval c.p*eval v.1+27*(eval c.q*eval v.2)))*j
  simp only [val_diff,pow_succ]
  simp only [eval] at hl hv he lw ⊢
  simp only [hl] at hv he lw ⊢
  linear_combination (eval c.den*eval c.d)*he -
    (eval c.d*euler (eval c.den)+(n:QSeries)*euler (eval c.den*eval c.d))*hv -
    y*lw + eval c.den*eval v.1*hs.1 + eval c.den*eval v.2*hs.2

lemma contract_sound (c : Params) (f j : QSeries) (hs : System (eval c.d) (eval c.p) (eval c.q) f j)
    (os : List ZP) (n : ℕ) (v : Pair) (y : QSeries)
    (hv : eval c.den*(eval (l c))^n*y=eval v.1*f+eval v.2*j) :
    eval c.den*(eval (l c))^n*(eval (l c))^os.length*applyO os y =
      eval (contract c os n v).1*f+eval (contract c os n v).2*j := by
  induction os generalizing n v y with
  | nil => simp [contract,eval,val,applyO]
  | cons o os ih =>
    have ht := ih (n+1) (advanceRow c n v) (euler y) (advance_sound _ _ _ _ _ _ hs hv)
    simp only [contract,List.length_cons,applyO,eval,val_add,val_mul,val_power] at *
    rw [pow_succ] at ht ⊢
    linear_combination val X o*(val X (l c))^os.length*val X (l c)*hv + ht

def zeroTest (v : ZP) := v.all (· == 0)
lemma of_zeroTest (v : ZP) (h : zeroTest v=true) : eval v=0 := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    simp [zeroTest] at h
    simp [eval,val,h.1,show val X v=0 from ih (by simpa [zeroTest] using h.2)]
theorem annihilates (c : Params) (os : List ZP) (f j y : QSeries)
    (hs : System (eval c.d) (eval c.p) (eval c.q) f j)
    (hy : eval c.den*y=eval c.a*f+eval c.b*j)
    (hd : eval c.den≠0) (hl : eval (l c)≠0)
    (hz : let v := contract c os 0 (c.a,c.b); zeroTest v.1=true ∧ zeroTest v.2=true) :
    applyO os y=0 := by
  have ht := contract_sound c f j hs os 0 (c.a,c.b) y (by simpa using hy)
  rw [of_zeroTest _ hz.1,of_zeroTest _ hz.2] at ht
  simpa [hd,hl] using ht
end ArrayDecomposition.Cert

/-! ## Coefficients of an annihilating operator -/

namespace ArrayDecomposition.Cert
open PowerSeries
def entry : ZP → ℕ → ℤ
  | [],_ => 0
  | a::_,0 => a
  | _::p,n+1 => entry p n
lemma entry_large (p : ZP) (n : ℕ) (hn : p.length≤n) : entry p n=0 := by
  induction p generalizing n with
  | nil => rfl
  | cons a p ih => cases n with
    | zero => simp at hn
    | succ n => exact ih n (by simpa using hn)
lemma coeff_val (p : ZP) (n : ℕ) : coeff n (eval p)=(entry p n:ℚ) := by
  induction p generalizing n with
  | nil => simp [entry,eval,val]
  | cons a p ih =>
    have e : (a:QSeries)=C (a:ℚ) := (map_intCast (C : ℚ →+* QSeries) a).symm
    cases n with
    | zero =>
      simp only [eval,val,entry,e,map_add,coeff_zero_C,coeff_zero_X_mul,add_zero]
    | succ n =>
      simp only [eval,val,entry,e,map_add,coeff_C,if_neg (Nat.succ_ne_zero n),zero_add,coeff_succ_X_mul]
      exact ih n
def col (i : ℕ) (os : List ZP) : ZP := os.map (fun p => entry p i)
lemma coeff_pmul (p : ZP) (y : QSeries) (n k : ℕ) (hn : k≤n) (hp : p.length≤k+1) :
    coeff n (eval p*y)=∑ i ∈ Finset.range (k+1), (entry p i:ℚ)*coeff (n-i) y := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_val]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro i hi hk
  simp only [Finset.mem_range] at hi hk
  rw [entry_large _ _ (by omega)]; simp
theorem coeff_op (os : List ZP) (y : QSeries) (n k : ℕ) (hn : k≤n) (hp : ∀ p∈os, p.length≤k+1) :
    coeff n (applyO os y)=∑ i ∈ Finset.range (k+1), val ((n-i:ℕ):ℚ) (col i os)*coeff (n-i) y := by
  induction os generalizing y with
  | nil => simp [col,val,applyO]
  | cons o os ih =>
    rw [applyO,map_add,coeff_pmul o y n k hn (hp o (by simp)),ih (euler y) (fun p h => hp p (by simp [h])),← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp [col,val,coeff_euler]
    ring
end ArrayDecomposition.Cert

/-! ## Certificate for the dominant branch -/

namespace ArrayDecomposition.Cert
open PowerSeries
def parsA : Params := ⟨[1,-4,4],[1,-9,6,16],[2,-12,-30,-16],[0,0,2],[0,0,6,720,-684,60],[-1,-14,-154,3014,-3038,368]⟩
def opsA : List ZP := [[0,70237440,-6007680],
  [-264280800,-301669824,19784928],
  [731028280,247628960,-4709984],
  [-839628644,203962220,-38041016],
  [529291854,-454129200,45190656],
  [-201841227,320683293,-13412952],
  [47934180,-119682360,-7239456],
  [-6950286,25347330,6316056],
  [564246,-2886840,-1679616],
  [-19683,137781,157464]]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 4000000 in
theorem certA : let v := contract parsA opsA 0 (parsA.a,parsA.b)
    zeroTest v.1=true ∧ zeroTest v.2=true := by
  decide +kernel
theorem relationA : applyO opsA Bgf=0 := by
  let z := alpha
  have he : eval parsA.den = bden X ∧ eval parsA.d = da X ∧
      eval parsA.p = pa X ∧ eval parsA.q = qa X := by
    refine ⟨?_,?_,?_,?_⟩ <;> norm_num [parsA,eval,val,bden,da,pa,qa]
    all_goals ring
  apply annihilates parsA opsA (F.subst z) (J.subst z)
  · simpa only [he.2.1,he.2.2.1,he.2.2.2,z] using alpha_system
  · rw [he.1,b_spec]
    norm_num [bnum,parsA,eval,val,z]
    ring
  · rw [he.1]; intro h; have := congrArg constantCoeff h; norm_num [bden,map_ofNat] at this
  · rw [show eval (l parsA)=eval parsA.den*eval parsA.d from val_mul _ _ _,he.1,he.2.1]
    intro h; have := congrArg constantCoeff h; norm_num [bden,da,map_ofNat] at this
  · exact certA
end ArrayDecomposition.Cert

/-! ## The second differential operator -/

namespace ArrayDecomposition.Cert
open PowerSeries
def parsB : Params := ⟨[1,10,48,144,288,384,320,128],[1,7,14,0,-56,-112,-64],[2,12,-6,-104,-24,192,128],[0,0,2,8,8],[0,0,18,396,2556,5004,-5256,-24048,-15264,-9216,-23040],[-3,-12,198,2286,10386,17388,-19152,-88704,-75168,-69312,-104448,9216]⟩
def opsB : List ZP := [[0,1033401600,28946030400,1338624000,877363200,-103219200],
  [-67564728000,38906809920,-57611196720,-6980352000,-4924224000,108057600],
  [209917075200,-15935483872,-60161528,3668642400,7792491584,102935296],
  [-269762327860,-113014610020,63341545100,5893341584,-3452570128,-224240896],
  [191547055434,182182977676,-49064032534,-5703483528,-3556515080,377483072],
  [-83263655780,-132000339515,8376643792,57027244,4884077248,-428225984],
  [22650137769,55643605077,7539303576,1633027260,-1783362192,115220640],
  [-3556979820,-14446810695,-5391302820,-571717908,-251031504,116291712],
  [159523557,2180974173,1644898218,-70291164,348366120,-68935584],
  [59758920,-116368290,-267220584,88461432,-69947136,-1383552],
  [-15335838,-22262688,17749962,-21806280,-8787528,6823872],
  [1831680,5475465,1365120,1809324,4828032,-599616],
  [-126441,-540999,-369684,124092,-440640,-230688],
  [4860,27135,28512,-32076,-28512,20736],
  [-81,-567,-810,1620,4536,2592]]

end ArrayDecomposition.Cert

/-! ## Integer evaluation with a certified coefficient bound -/

namespace ArrayDecomposition.Cert
open PowerSeries

def mass : ZP → ℕ
  | [] => 0
  | a::p => a.natAbs+mass p

lemma mass_add (p q : ZP) : mass (add p q) ≤ mass p+mass q := by
  induction p generalizing q with
  | nil => simp [add,mass]
  | cons a p ih =>
    cases q with
    | nil => simp [add,mass]
    | cons b q =>
      simp only [add,mass]
      have ha := Int.natAbs_add_le a b
      have hi := ih q
      omega

lemma mass_scale (a : ℤ) (p : ZP) : mass (scale a p)=a.natAbs*mass p := by
  induction p with
  | nil => simp [scale,mass]
  | cons b p ih =>
    change (a*b).natAbs+mass (scale a p)=a.natAbs*(b.natAbs+mass p)
    rw [ih,Int.natAbs_mul,Nat.mul_add]

lemma mass_mul (p q : ZP) : mass (mul p q) ≤ mass p*mass q := by
  induction p with
  | nil => simp [mul,mass]
  | cons a p ih =>
    calc
      _ ≤ _ := mass_add (scale a q) (0::mul p q)
      _ ≤ _ := by simpa [mass_scale,mass,Nat.add_mul] using Nat.add_le_add_left ih (a.natAbs*mass q)

lemma pack_zero {b : ℕ} (p : ZP) (hs : mass p<b) (hv : val (b:ℤ) p=0) : eval p=0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [val,Int.cast_id] at hv
    change a.natAbs+mass p<b at hs
    have ha : a=0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      (show (b:ℤ) ∣ a from ⟨-val (b:ℤ) p, by linarith⟩)
      (by simpa using (show a.natAbs<b by omega))
    subst a
    have hb : (b:ℤ)≠0 := by exact_mod_cast (show b≠0 by omega)
    have ht : val (b:ℤ) p=0 := (mul_eq_zero.mp (by simpa only [zero_add] using hv)).resolve_left hb
    have hh := ih (by simpa [mass] using hs) ht
    change val (X : QSeries) p=0 at hh
    simp [eval,val,hh]

inductive PExpr where
  | atom (p : ZP)
  | plus (a b : PExpr)
  | prod (a b : PExpr)
  | times (k : ℤ) (a : PExpr)
  | raised (a : PExpr) (n : ℕ)

namespace PExpr
def coeffs : PExpr → ZP
  | atom p => p
  | plus a b => add a.coeffs b.coeffs
  | prod a b => mul a.coeffs b.coeffs
  | times k a => scale k a.coeffs
  | raised a n => power a.coeffs n

def atValue {R : Type*} [CommRing R] (t : R) : PExpr → R
  | atom p => val t p
  | plus a b => atValue t a+atValue t b
  | prod a b => atValue t a*atValue t b
  | times k a => k*atValue t a
  | raised a n => (atValue t a)^n

def bound : PExpr → ℕ
  | atom p => mass p
  | plus a b => a.bound+b.bound
  | prod a b => a.bound*b.bound
  | times k a => k.natAbs*a.bound
  | raised a n => a.bound^n

lemma eval_coeffs {R : Type*} [CommRing R] (t : R) (a : PExpr) :
    val t a.coeffs=a.atValue t := by
  induction a <;> simp_all [coeffs,atValue,val_add,val_mul,val_scale,val_power]

lemma mass_power (p : ZP) (n : ℕ) : mass (power p n) ≤ (mass p)^n := by
  induction n with
  | zero => simp [power,mass]
  | succ n ih => simpa [power,pow_succ] using
      (mass_mul (power p n) p).trans (Nat.mul_le_mul_right (mass p) ih)

lemma bound_coeffs (a : PExpr) : mass a.coeffs ≤ a.bound := by
  induction a with
  | atom p => rfl
  | plus a b ha hb => exact (mass_add _ _).trans (Nat.add_le_add ha hb)
  | prod a b ha hb => exact (mass_mul _ _).trans (Nat.mul_le_mul ha hb)
  | times k a ha => simpa [bound,coeffs,mass_scale] using Nat.mul_le_mul_left k.natAbs ha
  | raised a n ha => exact (mass_power _ _).trans (Nat.pow_le_pow_left ha _)

theorem checkedEq (a b : PExpr) (base : ℕ)
    (small : a.bound+b.bound<base) (same : a.atValue (base:ℤ)=b.atValue (base:ℤ)) :
    a.atValue (X : QSeries)=b.atValue X := by
  let z := plus a (times (-1) b)
  have hz : mass z.coeffs < base := lt_of_le_of_lt z.bound_coeffs (by simpa [z,bound] using small)
  have hp := pack_zero z.coeffs hz (by simpa [eval_coeffs,z,atValue,sub_eq_add_neg] using sub_eq_zero.mpr same)
  change val (X : QSeries) z.coeffs=0 at hp
  apply sub_eq_zero.mp
  simpa [eval_coeffs,z,atValue,sub_eq_add_neg] using hp
end PExpr

def weighted (n : ℕ) : ZP → ZP
  | [] => []
  | a::p => ((n:ℤ)*a)::weighted (n+1) p

lemma eval_weighted (p : ZP) (n : ℕ) : eval (weighted n p)=(n:QSeries)*eval p+euler (eval p) := by
  induction p generalizing n with
  | nil => simp [weighted,eval,val,euler]
  | cons a p ih =>
    change (((n:ℤ)*a:ℤ):QSeries)+X*eval (weighted (n+1) p)=
      (n:QSeries)*((a:QSeries)+X*eval p)+euler ((a:QSeries)+X*eval p)
    rw [ih]
    simp [euler,Derivation.leibniz,smul_eq_mul,Derivation.map_intCast]
    ring
end ArrayDecomposition.Cert

/-! ## Checking the derivative rows and their weighted sum -/

namespace ArrayDecomposition.Cert
open PowerSeries PExpr

def sameValue (base : ℕ) (a b : PExpr) : Bool :=
  decide (a.bound+b.bound<base) && decide (a.atValue (base:ℤ)=b.atValue (base:ℤ))
lemma of_sameValue (base : ℕ) (a b : PExpr) (h : sameValue base a b=true) :
    a.atValue (X : QSeries)=b.atValue X := by
  simp only [sameValue,Bool.and_eq_true,decide_eq_true_eq] at h
  exact checkedEq _ _ _ h.1 h.2

def stepExpr (c : Params) (n : ℕ) (v : Pair) : PExpr × PExpr :=
  let den := atom c.den
  let d := atom c.d
  let ll := prod den d
  let dden := atom (weighted 0 c.den)
  let dd := atom (weighted 0 c.d)
  let off := plus (prod d dden) (times n (plus (prod dden d) (prod den dd)))
  let a := atom v.1
  let b := atom v.2
  (plus (plus (prod ll (atom (weighted 0 v.1))) (times (-1) (prod off a)))
      (times 6 (prod den (prod (atom c.q) b))),
   plus (plus (prod ll (atom (weighted 0 v.2))) (times (-1) (prod off b)))
      (prod den (plus (prod (atom c.p) a) (times 27 (prod (atom c.q) b)))))

lemma step_eval (c : Params) (n : ℕ) (v : Pair) :
    eval (advanceRow c n v).1=(stepExpr c n v).1.atValue X ∧
    eval (advanceRow c n v).2=(stepExpr c n v).2.atValue X := by
  simp only [advanceRow,stepExpr,atValue,l,eval,val_add,val_mul,val_scale,val_diff]
  simp only [← show ∀ p : ZP, eval p=val (X:QSeries) p from fun _=>rfl,
    eval_weighted,Nat.cast_zero,zero_mul,zero_add,euler_mul]
  exact ⟨trivial,trivial⟩

def tableCheck (base : ℕ) (c : Params) : ℕ → Pair → List Pair → Bool
  | _,_,[] => true
  | n,v,w::ws =>
    let z := stepExpr c n v
    (sameValue base z.1 (atom w.1) && sameValue base z.2 (atom w.2)) &&
      tableCheck base c (n+1) w ws

def sumExpr (c : Params) : List ZP → List Pair → PExpr × PExpr
  | o::os,v::vs =>
    let h := prod (atom o) (raised (prod (atom c.den) (atom c.d)) (os.length+1))
    let w := sumExpr c os vs
    (plus (prod h (atom v.1)) w.1,plus (prod h (atom v.2)) w.2)
  | _,_ => (atom [],atom [])

def pairEq (v w : Pair) : Prop := eval v.1=eval w.1 ∧ eval v.2=eval w.2

lemma advance_congr (c : Params) (n : ℕ) (v w : Pair) (h : pairEq v w) :
    pairEq (advanceRow c n v) (advanceRow c n w) := by
  obtain ⟨ha,hb⟩ := h
  simp only [pairEq,advanceRow,eval,val_add,val_mul,val_scale,val_diff]
  change val (X:QSeries) v.1=val X w.1 at ha
  change val (X:QSeries) v.2=val X w.2 at hb
  simp only [ha,hb,and_self]

lemma of_step (base : ℕ) (c : Params) (n : ℕ) (v w : Pair)
    (h : sameValue base (stepExpr c n v).1 (atom w.1)=true ∧
      sameValue base (stepExpr c n v).2 (atom w.2)=true) :
    pairEq (advanceRow c n v) w :=
  ⟨(step_eval c n v).1.trans (of_sameValue _ _ _ h.1),
   (step_eval c n v).2.trans (of_sameValue _ _ _ h.2)⟩

lemma eval_contract_table (base : ℕ) (c : Params) (os : List ZP) (n : ℕ) (v w : Pair)
    (ws : List Pair) (hw : pairEq v w) (hn : os.length=(w::ws).length)
    (hh : tableCheck base c n w ws=true) :
    eval (contract c os n v).1=(sumExpr c os (w::ws)).1.atValue X ∧
    eval (contract c os n v).2=(sumExpr c os (w::ws)).2.atValue X := by
  induction os generalizing n v w ws with
  | nil => simp at hn
  | cons o os ih =>
    cases ws with
    | nil =>
      have ho : os=[] := by simpa using hn
      subst os
      simp only [contract,sumExpr,atValue,eval,val_add,val_mul,val_power,l,val,List.length_nil]
      obtain ⟨ha,hb⟩ := hw
      simp only [eval] at ha hb
      simp [ha,hb]
    | cons x xs =>
      simp only [tableCheck,Bool.and_eq_true] at hh
      have he := advance_congr c n v w hw
      have hs := of_step base c n w x hh.1
      have ht := ih (n+1) (advanceRow c n v) x xs ⟨he.1.trans hs.1,he.2.trans hs.2⟩
        (by simpa using hn) hh.2
      obtain ⟨ha,hb⟩ := hw
      simp only [sumExpr,atValue,contract,eval,val_add,val_mul,val_power,l] at ⊢
      simp only [eval] at ha hb ht
      rw [ha,hb,ht.1,ht.2]
      simp only [and_self]

theorem annihilates_table (base : ℕ) (c : Params) (os : List ZP) (ws : List Pair)
    (f j y : QSeries) (hs : System (eval c.d) (eval c.p) (eval c.q) f j)
    (hy : eval c.den*y=eval c.a*f+eval c.b*j) (hd : eval c.den≠0) (hl : eval (l c)≠0)
    (han : os.length=ws.length+1) (ht : tableCheck base c 0 (c.a,c.b) ws=true)
    (hz : sameValue base (sumExpr c os ((c.a,c.b)::ws)).1 (atom [])=true ∧
      sameValue base (sumExpr c os ((c.a,c.b)::ws)).2 (atom [])=true) : applyO os y=0 := by
  have h := contract_sound c f j hs os 0 (c.a,c.b) y (by simpa using hy)
  have t := eval_contract_table base c os 0 (c.a,c.b) (c.a,c.b) ws ⟨rfl,rfl⟩ han ht
  rw [t.1.trans (of_sameValue _ _ _ hz.1),t.2.trans (of_sameValue _ _ _ hz.2)] at h
  simpa [atValue,val,hd,hl] using h
end ArrayDecomposition.Cert

/-! ## Annihilation of the second branch -/

namespace ArrayDecomposition.Cert
open PowerSeries PExpr

/-- Coefficient vectors of the successive denominator-cleared Euler derivatives. -/
private def brow1 : Pair :=
  ([0,0,0,972,25272,298188,2117556,10063656,33246720,74460384,92316672,-44910720,-522955008,-1378169856,
    -2252178432,-2434516992,-1274462208,1429069824,5223481344,8697839616,9680781312,7141588992,3085959168,
    566231040],
   [0,18,684,14202,187002,1644192,10075716,44347464,141349248,315063072,407708928,-119088000,-2123474688,
    -6023734272,-10541288448,-12190169088,-6751789056,7559995392,26981203968,41818816512,42023190528,27195604992,
    9503244288,717225984,-301989888])
private def brow2 : Pair :=
  ([0,0,0,3132,135648,2799252,36734040,344991852,2472160392,14056660944,65022499872,248423744448,789027302016,
    2074828829184,4413217305600,7037191885824,5881273104384,-9519098130432,-57371018452992,-157288543911936,
    -309423783739392,-461104512565248,-487963595243520,-244534893871104,278146460418048,762889818341376,
    570889422766080,-859759209086976,-3390367919505408,-5942062507622400,-7120438677209088,-6314831426617344,
    -4191541128069120,-2036706777759744,-685579859656704,-142867792134144,-13915694039040],
   [0,18,1188,44946,1062792,16910226,193900032,1687790196,11577998088,64272126096,293980282848,1119971162304,
    3565315184256,9416364599808,20080940451840,31802457904128,24965070833664,-49892466733056,-274275900776448,
    -722792739078144,-1360483834134528,-1914124493979648,-1866079564333056,-775413931180032,1061013306212352,
    2087002683998208,-41897775071232,-6652695033151488,-16087604181073920,-23802223137914880,-25396143131197440,
    -20214199892312064,-11830655591645184,-4788660901773312,-1126746015399936,-42829413875712,50405736185856,
    9895604649984])
private def brow3 : Pair :=
  ([0,0,0,9612,581796,17077284,324631476,4502843028,48676395204,427670996040,3143965599072,19751877664416,
    107737102883520,516275277327360,2192114247275520,8293014497286144,28022019294845952,84482541661685760,
    225963024547553280,529217310225899520,1055692182519595008,1678116819009798144,1673299840251985920,
    -921322643358744576,-9848315390549557248,-30235207406406598656,-66396288345912115200,-118433017539952902144,
    -181420370832679501824,-253066351856169517056,-350737724030853316608,-523436557069952483328,
    -828983885325473415168,-1256933381353601236992,-1630892370745563807744,-1589688288402940624896,
    -743753631857350017024,1024964444511742722048,3330362110945926316032,5365769686576376315904,
    6334366789195140169728,5935661675249726914560,4521783110289925865472,2808593480693802074112,
    1408727128099182870528,558705452609515290624,169049543334653067264,36727101251811016704,5108981933530939392,
    341992096703447040],
   [0,18,1890,120078,4426038,105911442,1811072106,23629297140,246054276036,2111441897016,15286552579584,
    95037149705184,514212757273152,2445788488020480,10300556490204672,38590605942552576,128866162330119168,
    383121397396445184,1008616184127406080,2322305924486160384,4553519925312110592,7124819105130872832,
    7030415845191057408,-3691764281885589504,-40265539045323964416,-124647139929564905472,-279642383777229963264,
    -519560200591239020544,-847568300512741687296,-1273081280308287897600,-1845283681014021881856,
    -2658804125524920631296,-3760738193404575350784,-4941056575894305374208,-5541448365324770476032,
    -4553316641926507659264,-1176959509046117793792,4392518979505052712960,10597319125338389741568,
    15109127200274066178048,16171964586627214344192,13709516676581799493632,9276368206767631368192,
    4917530075938399715328,1934632654066082119680,482156182048308461568,19087513062098337792,
    -41227780576298139648,-18275677656613650432,-3736580315833958400,-324259173170675712])
private def brow4 : Pair :=
  ([0,0,0,29052,2256768,85835376,2135210760,39150811296,565378727976,6708806017164,67370447147400,
    585057641894064,4465980772966944,30341757315215232,185229878607472896,1023423739486838784,
    5144949476608094208,23622374060734731264,99303287513126787072,382748127874837180416,1353210638372096385024,
    4386359548127703416832,13015267434345755934720,35247866744984162992128,86685659512975445852160,
    191909507900169822142464,376306387062475192270848,631544133448218477330432,827014777420139596873728,
    531720309228772867964928,-1288205091227277755154432,-6720186221366278719799296,-19502773832725737051783168,
    -45689654243539530981310464,-94048639712449829932105728,-175295721485382061935034368,
    -298497384847992656039510016,-462868687654163612266659840,-645416263505281881181519872,
    -790581731768825001390637056,-815079006555112285862363136,-642161621128455222686908416,
    -265609323435747013124161536,185454156295747684911808512,435911001901544836392026112,
    155021950409826419683098624,-864285435382620092224241664,-2530869416975664777560850432,
    -4415015017807951166850465792,-5908377981604288442954416128,-6513528262023804883965050880,
    -6086686518988451054358626304,-4879534307242216847239544832,-3367498371817162920765161472,
    -1996300682411328124049424384,-1009659171970223403549327360,-430654719438738991129559040,
    -152241780449533404043542528,-43476507403813647663759360,-9647674748608612021567488,
    -1561887694218432721453056,-164142587532381410820096,-8404797768583914455040],
   [0,18,2988,314532,16666884,544816980,12525433740,219116715174,3068866879272,35639953120548,352052497256616,
    3015089966464848,22720321953409248,152385885523140480,917929682010784512,5001181129509788160,
    24780006099241648128,112119450011442072576,464619963749523388416,1766838733316478185472,
    6171762531703802388480,19803629179697800790016,58308646612783165046784,157135637534497373749248,
    385767920313960973074432,855487250070815571443712,1686614361496496369565696,2858003558297610391388160,
    3802874540485843108233216,2564513348252192326287360,-5669750749998278303023104,-30713942410247624686829568,
    -89949139779317262566031360,-210442433469242844194537472,-428734722253850402938159104,
    -785053336285794406338920448,-1307855023788190840960057344,-1986572677893910093312819200,
    -2738372051270712249110495232,-3389005282938653033241772032,-3700426093999039512689246208,
    -3470892290208305400023875584,-2691066564741494855341965312,-1672486144881370692669407232,
    -1023715952654758136506220544,-1400002250925497670508216320,-3105888174582060402855641088,
    -5792499762542834612309065728,-8505905188121393673818603520,-10136401672448166266463584256,
    -10015268102439563826919636992,-8261356348852601390245085184,-5647741978794140048686055424,
    -3113804800643477682260017152,-1285739300846710252332122112,-298265130214706394943193088,
    65405843646948281143001088,113893707611308377778421760,68846326724134184920547328,27386634690147685320622080,
    7708637967483634672730112,1500370540921184808075264,183100075832631795646464,10625324586456701730816])
private def brow5 : Pair :=
  ([0,0,0,87372,8281548,386908488,11903888304,271876577328,4925924667936,73867641014916,944129411624052,
    10507423445343432,103462033808123712,912313346438735712,7271179462017263232,52753852023236721792,
    350337537159608155392,2138849574833917827072,12045717589075066994688,62757147561433672974336,
    303169006898002842034176,1360670634645835142283264,5683236760181427711492096,22122180215179669085257728,
    80343853922273052835971072,272488972549194952898641920,863461296143406256357638144,
    2556560238656935768432312320,7068339511115243379137445888,18218549082209035041160298496,
    43634069344661165146122485760,96522814710265450659575758848,195012927707590457536775454720,
    351982235926431663958309994496,539597292040199116667058388992,599443091703113266597661245440,
    54638712131092546400462831616,-2223273370734310548870424166400,-8508677376176647926631033208832,
    -22797020678054123603350794534912,-51206400330830406360412125659136,-101753646584428502460597603926016,
    -182996068659835160073955291693056,-301362958756605159729843035701248,-457877705334537051497491127599104,
    -646126282445775596695963412987904,-853838618382507640958258742558720,-1069031381922759852617395385401344,
    -1287791180152985508670736374431744,-1516177984218793278007446255697920,-1757700440014584292639038196678656,
    -1984790869794357671856286489116672,-2107361651794839482329747628752896,-1965179826171306118247773712154624,
    -1369450449163588036473924567957504,-194337008902455094290149277696000,1519596881659921776275866968391680,
    3513949903870297857491101286400000,5363239625240656032297900406996992,6622978256072256132685761198686208,
    7006557607152590654644545984135168,6496846804415092591422904901566464,5333694957776351477035813954387968,
    3891981152164611862272810575462400,2524642570051883327813365952151552,1452101471852331813569678486274048,
    736876969761784856360422169640960,327449552123612067003156500840448,126104333643381630182330065747968,
    41496270225400707655837931274240,11443887642925642291626494656512,2574012957825272919470955823104,
    453640219067699545429908652032,58761476942946986086071533568,4975074480467448538016514048,
    206556309960718281647063040],
   [0,18,4878,851580,60785676,2544075684,73819520964,1624941103770,28678730836806,421198798687956,
    5286240008234244,57824370512599608,559666719206964288,4849520242042862496,37969139864700362880,
    270588872881727482752,1765554104138620753152,10597197381315192668160,58735177730319504844800,
    301547903170628613611520,1437727894633541352038400,6379325416379184317153280,26387616758395319563272192,
    101895334495329017828966400,367700944382008898798223360,1240869954955812122402095104,
    3917194985498119057171021824,11564871354269720938650009600,31901505492606962529431715840,
    82057454442586859807113740288,196100110643963680595959087104,432610962846869709091869032448,
    870826315633603011721776070656,1563626958460938725944436195328,2378153139162043685677427589120,
    2599080544636272801904160931840,111036122046964641582689550336,-10037401838102076129950853758976,
    -37767094975825757566545753538560,-100519976628567814535771565588480,-225308029605239701293959523336192,
    -448575401011840001908605720723456,-811799479151018227961225350742016,-1351494738291457610097890552709120,
    -2084692660245173061433917777641472,-2994564198183435283896300069715968,-4023515267215065066902959580774400,
    -5079722163434206111338661882626048,-6056043877159627759153758540398592,-6850465964968328758746755949920256,
    -7372699990280110856580535802658816,-7530367500809922225130490698924032,-7209391822205878436412481962246144,
    -6281513115572463115644220741779456,-4665322222575946157934239866159104,-2427721223324741162271669774974976,
    137339974109469255711772247064576,2532018209277209816942708722237440,4210557056493738705157734568820736,
    4807199408642487510299132930555904,4307498038777378812670304927612928,3053097377599594048630877199532032,
    1572004509478004447622032598761472,337634752767817888482992559489024,-404022319885049190122662058262528,
    -660864850689671606247705601376256,-598647255062156874429257547251712,-410109819231288617390091741954048,
    -227771550554647987059156810989568,-104685714439916858478846818648064,-39871703372922325432323796893696,
    -12453222866218261994745416908800,-3121258509860848308445431988224,-605325049824851304848937713664,
    -85422297012818653564895232000,-7814628724250483335366705152,-348170636049013202315378688])
private def brow6 : Pair :=
  ([0,0,0,262332,29343384,1626763500,59739743592,1638475496064,35867629145808,653718535184124,10211467348005768,
    139577551093438956,1695152757246170760,18502728195642481296,183095239479782321952,1653742839489921732672,
    13707114463537332870528,104719787703019756482048,740181296975146819163136,4856069359135635585159168,
    29656763885469829214306304,169039418796447051237801984,901384642039664984410128384,
    4506440485967861725589078016,21164980637245229525749727232,93549001038284908007212843008,
    389751770611203552159175802880,1532724851959724418624977633280,5695967411069428011312178790400,
    20021055793195349544052177502208,66601638039604534670036809285632,209737220697183366029305297502208,
    625165548082879769801159721615360,1762618068546443983431680963641344,4694521349716602458880413119021056,
    11784835357554700132051099255308288,27784287198873899979758502684917760,61168791439378130480450957670875136,
    124562269491156431773903655326973952,230663733606184506023284497249730560,
    375161863301365253575743902985486336,489679000816843280165392670301093888,
    335960898748029761745601490539511808,-699721353882632935473679011680354304,
    -3958018306304582200674730274489106432,-12034923077208670493786839780933238784,
    -29468754846336626908871079004962029568,-63474611595937336914289445353310650368,
    -124487511181603660018609285668060266496,-226144284387378033101513656698874626048,
    -384250280660796750400428903781430722560,-614295042254683947198220793302625550336,
    -927249522363844752337580818281894248448,-1323748073290473173183065880650932289536,
    -1787409491287697366665068934120737865728,-2279059328564936187256852652486339592192,
    -2734891017655204774669913203601515216896,-3072601690321929997979246669713574461440,
    -3209090955339873864307893218837671182336,-3090009908337483019571419157750964289536,
    -2724839957915630070366625811065259163648,-2213275878885374056341045351816338866176,
    -1744394883456559891370801605461984411648,-1555152739511581756789819835174715654144,
    -1851287980187560777862495254744808816640,-2716202480637458498523410250339610263552,
    -4049083534077846246080662742919077167104,-5569417396506959799452077787101601464320,
    -6897851807639182686061205767284288651264,-7685088643916045829691842003251811581952,
    -7733188530242251562323756217436148334592,-7055272964690856669884703111463217135616,
    -5850654950328675426457063541839792963584,-4414561477895800611551528016574521802752,
    -3029920833013781342913832659513174392832,-1888676771731237009952791944301343932416,
    -1066248295900117272470841819036829876224,-542972125739825730261369015630185889792,
    -248060221190681358634148445027915792384,-100957156861693959324462268657466081280,
    -36273958394980031491982040394308255744,-11373507674039755081800285978051477504,
    -3065402090377071494287891194357743616,-696077050959458569825066893944291328,
    -129528877804944182950493166067777536,-18969271742927973454489802055352320,
    -2050283391876859588390443414454272,-145412769804598265920613278285824,-5076327873594612489758221271040],
   [0,18,8352,2408526,219169656,11211741936,393591820968,10466337460050,223540043320800,3985457488609194,
    60945678164934936,815443230470567220,9690716936443345992,103479448383270342864,1001887684301589860448,
    8858730053200890676032,71949587535256046209920,539330375311803514248192,3746083959251413301329920,
    24191675878613661335881728,145677608417716298339880960,820115999553292944136151040,
    4326174362109414361273712640,21427031923919676895971999744,99824346838897801585617862656,
    438152370947110499143214039040,1814422909645905542678722904064,7097381357684710933839501066240,
    26250154094981144114295294394368,91868178283880977818652624551936,304374167815290726867106724315136,
    954849685176190995413083638202368,2835689299413483691088528283795456,7966812599516629739404480034635776,
    21146865935597625841410890035888128,52916861370789397287494284335906816,124396882848939044560048957320855552,
    273182906410999305169330787617603584,555216349577570070350596864525467648,
    1026917494125595954574656340886552576,1670089480260945219355184798443241472,
    2184392901419591947674649605080875008,1518181590572928265120134680719392768,
    -3050051219192254972479888084449624064,-17497072393169643166165843220801519616,
    -53465539338904861559976604636633104384,-131433911107067147211503292051697434624,
    -284132347501174330873066085214308007936,-559042496064939129952476698681278464000,
    -1018134151627671820883808442843341520896,-1732604775004881526721765340063907971072,
    -2770738748020984403154791812078434779136,-4178469566436470246103600682132372979712,
    -5954889257853216078743355299306485579776,-8028369116167309047559421300437086633984,
    -10242077602066444309489452240316579971072,-12358908814799946305566138939963512717312,
    -14093388848068730105965759140120923996160,-15170806533498080837998067952703456149504,
    -15402200357093035282866118551078747242496,-14751505738916403484014190616948760379392,
    -13364779742205519173209235056285345382400,-11538222312226797814904466454141382688768,
    -9624405315447982153578854304791924834304,-7907749006862494856672575686931610861568,
    -6504115141108156517496563788665392726016,-5337137241859421648314654698910267736064,
    -4209405668016545496696337842944908197888,-2934972722789459226056633402525258612736,
    -1461859315336332834865978539098247266304,83775968366746288615327154236960014336,
    1454817810062121814705078432615536525312,2405130008653759464276572630130685378560,
    2804709619449092905759378809549288898560,2687616550970768431251468338942825201664,
    2218044419106667188136040847021428441088,1606908107620545476851986988407661264896,
    1030204214057211421913717415171072196608,585842629804148853374091019280682319872,
    295105312269317982065518456112494411776,131115450924163579640414156075456004096,
    51020207040719959208633828311950163968,17212001546679338520033923665886183424,
    4964127195127852294865581455842476032,1200657416193167763469750169153568768,
    237029105267419329984379176131493888,36698439846538312167622058339991552,4180640111144179380088984565710848,
    311664248518002070026206601805824,11408855402054064613470328848384])
private def brow7 : Pair :=
  ([0,0,0,787212,101474532,6517836396,278936173260,8969632182072,231589247131152,5005824904652148,
    93174263552452572,1523301575693852052,22189989116303952804,291076915842351860040,3466138037771511900576,
    37709090364200162950944,376782131983365969401664,3473162492737203539276544,29652490240869789160782336,
    235306815395957301041409024,1741177238965815803017992192,12049469884654588936130125824,
    78196434069664361020285624320,477069319087483097511464730624,2742469635390598866779389476864,
    14885737525363177268131425583104,76433557302402169275879871610880,371891822526955746889415348060160,
    1717197028163108856856086934192128,7534713228061274374618851489349632,31452127795713424451903963107688448,
    125021916666338032700812606077665280,473602752413325922336104008738930688,
    1710787113171357122723527439123742720,5895409150277176376954315528504082432,
    19385075970165310548572979735319019520,60822675518777450259822360586163847168,
    182059852898030026485902917500609232896,519633614501426028908784173052787163136,
    1413006926372815632451481086615395237888,3655779434113814218441292012326691536896,
    8981325608798189710101076620476978036736,20889646494202456375009295417276614311936,
    45790108890201684056622524719529390505984,93908377278364171316894273977006285651968,
    177968754259047964010204544933322838507520,304429303832861922887040163900295737245696,
    445751796335895627321044885589549876510720,471474426186870171301471915092341132623872,
    127810551825408162898339338785931657216,-1884877735335411506012551138093729126023168,
    -7127719492195907328473543933826223224913920,-19471514713132246987335979773487819480104960,
    -45538733452131684515206376365904050054496256,-96147641397521705669525318527460490992418816,
    -187610835883584574877620200629476717573963776,-342518705614930130677573018976528064703365120,
    -589274172730967310096851361116599827283574784,-959549635829160628027516278344939476736802816,
    -1483059324807801744986888351561343397967953920,-2179723230546200260795728613623127438063042560,
    -3050426049475337025215560617046723374889304064,-4068845493299250558257049780267190867049054208,
    -5177627960068050667061029377236312313003245568,-6291786730721801389535479289180587158002466816,
    -7310139833526717867585557645478949850594672640,-8132240657680523671774032088057705913634521088,
    -8674984405870043262009309681539595145983295488,-8881965324939486650284558208948633711199387648,
    -8721323902468822524764837477285770937713557504,-8174007029166140550711093162027610603599691776,
    -7221243742624074408818995197258615422208442368,-5843148508932316565350477829830544617950412800,
    -4036200045077283569762370286966931242660921344,-1846302272831593944505173599181881752651038720,
    598423242430944816390287496649118371842883584,3077020956343649833799778399158729677083770880,
    5303019638762292938727491644301766711375298560,6988232704585883795151128711136068925917233152,
    7921883403327870156316000429311453113484312576,8033103139936525305457010141073363161195741184,
    7410028741481514281174373093586380143481323520,6267724723314279351414809760317463977929998336,
    4879679249641693665181356615588825639067582464,3501650924489933053982148199267982024739127296,
    2315787234632425250777671749081323523230662656,1409679924790398368480061417647434019201089536,
    788090980510799778636172550889130342767132672,403380819618830832273816477939853061699665920,
    188272308266196880583284319538344099907108864,79725668483643796415433542252931517123657728,
    30439959530606858033573823865223441339645952,10398938488772929313317979943504437336604672,
    3148449212720508188649929495479391140970496,834771782896972413391414180134118093750272,
    190866844340015620270120728134877607624704,36878404155461387792944417296518869942272,
    5855649496345090561883647239560689090560,733672716588230048395550569540349853696,
    68013329593216755030521152015945433088,4147138904143606081609538109463068672,
    124755833821461196548298045957079040],
   [0,18,14994,7070634,784681362,47444036904,1956792948840,61155891928134,1539083291690430,32442328990029546,
    588609112577171778,9374727063661136100,133003801792050461316,1699720584571389438072,19735828983464759429760,
    209644679868435389773152,2048784663822785743444416,18506583525572499421147392,155136477449879792048254464,
    1211099170608116120312294400,8832298337510165536757483520,60340542353549672398641045504,
    387154817054168721234482331648,2338292384318624078499582836736,13321729525091668872102934069248,
    71729232639318920810870264659968,365640004621317107600377832669184,1767286260760581115290889211215872,
    8110686367234637710819179160928256,35386498611548713170448960681672704,146929740073181497172169952164052992,
    581123399385413120552769272823152640,2190983475125118833613244822041133056,
    7879108686990858068976996116236075008,27037341225146609313062763733098430464,
    88552844484598494658546493729758248960,276826600628412007117870891641423790080,
    825835946290855709255306284836694523904,2349913950425452802704108456960025690112,
    6372630719348256746988707393208745721856,16448395034023256601791063134209130364928,
    40327775476820758996590234268496081977344,93640731546759927029798713486760359231488,
    204983742009265249249099737095659025596416,419953087462385868249587938222486163816448,
    795261468787206532512794503308102932103168,1359643642345290922071456976989560342839296,
    1990125334347547776667177691720811295014912,2104292161236787520762416037732138455400448,
    -1260385052084627625433043233557014642688,-8421004704912466541826185615101903780184064,
    -31843702609624491360107988696680050383126528,-87007629537403029156132383098054380978438144,
    -203552505007063447075449445194355411481788416,-429966417900715676479822377528405669049270272,
    -839546206340247541584765333180886205620813824,-1534243537603678104179433593652586824471674880,
    -2643241288858438247316980274389578249245032448,-4312632411244450787216544930463476205567868928,
    -6683343555493708421041345973341879948434997248,-9857008143043253849991359242468979855704719360,
    -13853827679159479500167034561401817184547635200,-18571585004697643486894684362363625490677235712,
    -23758905723911980696174783158639673658295975936,-29016193693081107118182835628133359757092192256,
    -33832734354925305343661751565892852385790820352,-37658663492910042970765879226561889900284608512,
    -39998870954338521942276972171706788985379487744,-40507220833081912078359872064611961295708618752,
    -39057899127841435963265222804137308945251303424,-35777233678459199371149591580908521729827012608,
    -31030742916770930855584777614244743287666638848,-25370770021131252557127750926195396451810410496,
    -19455487326313106994509297458757199542360211456,-13950445086627892950309846321973180388012457984,
    -9423527461497818091077139551970628560306044928,-6247558534187627451341732669720997594786693120,
    -4531359345792025524977950188894926986794762240,-4103186132554228701085870238410218258063949824,
    -4562168021523772194428129141766375820801081344,-5391794422521892680393911027355784803080208384,
    -6103194078717712078740459727926886315358945280,-6359883259609378145269028126425157374593466368,
    -6041243271325748931797516277373290675267698688,-5228242494381695406315450751177819015436304384,
    -4128105081538818126241549192771081082624802816,-2977002445560752971710172712548246770155520000,
    -1961069071119615321529363805539306886934822912,-1178886928984762724256176318936397125259362304,
    -645388096211312728012866811176452298853318656,-320744724010378045385412076439739357336698880,
    -144077305123008969736447170949057523610550272,-58165323379643807581423339470945002239033344,
    -20951981586555541506379770344885730731360256,-6672686523609375514113867962255551758336000,
    -1857043515278260886765847043645494471426048,-444863534514312385591156905556671398412288,
    -89907588402632811505495424692005000708096,-14910661319966246548612308425309700489216,
    -1948802293535248380340584062789282168832,-188242865462316331227361740322196422656,
    -11948391582872603383105954169952927744,-373845373814507589254195735703846912])
private def brow8 : Pair :=
  ([0,0,0,2361852,344678544,25212912984,1236897183384,45902276859996,1376419924169784,34738096059880380,
    758012631011516880,14566625134914099672,249762308684484979368,3858155186371374776652,54098512174093027316616,
    692819891465339405335536,8146578640018447629133344,88363698646724957919085056,887852705289943728136568832,
    8295442873388237902967838720,72325780798698736623275765760,590334448396840827415865210880,
    4524113484688476756404868157440,32641325575168181946905381511168,222262245655732977153560131977216,
    1431509393125565473131275715772416,8738334505055290849382675537657856,50647600938048081448606625554366464,
    279186887735324089934087126547431424,1465795774849685833693191479476617216,
    7339431319161062669596828238923431936,35088687201235847367347203910516342784,
    160337381891678736677914718730354425856,700904510968142000244583442906081132544,
    2933476980841333860509579325697985347584,11762577147278690557036179825703218315264,
    45213627997447908236771173962226423824384,166682622128272424521958144850804307132416,
    589560212458258126141854708827884194103296,2001242986036153353404208401907966661361664,
    6520381560568657154719626175544448918749184,20392035216561246656735988372621980457762816,
    61208504528938408194930056690722745282985984,176278489262494717787952806120373493042249728,
    486855712379765317496775227686241246568775680,1288449751711197151015957175940841950066769920,
    3263520412357329790551652292612883768724684800,7897811504693409913915885371492209959517552640,
    18215135746395815372984335790996115991258202112,39886842263436211657530149592372582231859789824,
    82447185386427626266332939100703157986864922624,159349486503901882964392021035891031347679985664,
    283154513718506372087444388698334631850353360896,446951283313085010352724037314328585445111234560,
    573305961944040194537450564244508687722382098432,395489443092865519038836456819854863474383388672,
    -788958567551800509792355997702845901409758478336,-4583809002635228037679829111675212679638620831744,
    -14301680619521090887239262941019810723868543287296,-36251298233771287594435619310800609689609923723264,
    -81613642072064862474605155578963155425011280379904,-168908739054528234595116325081546487208292248453120,
    -326836259738587013297625265028856066982246738821120,-596934887187995110530202419118194142151135861932032,
    -1035090501186913704046673695630365893879876416438272,-1710548556830321472826504771613971125586075846705152,
    -2700942755374204533120946059976848673236808020000768,-4082164497651180524179300765225002765761690512392192,
    -5912835149846517163236164559681149014863791630843904,-8214704886265592198192993794340085464210907951267840,
    -10952221733129193483383291042827668634820515159080960,
    -14016250414117421604865643196633802317272970292101120,
    -17217771915540033951234929171625734742878144723681280,
    -20296735732284937530059163800295898587167984185245696,
    -22948787880339388640657928345961459585925507041984512,
    -24868614027599208149179298797367305907238355957972992,
    -25803921570500498802246491272996034466537575905492992,
    -25609816848545853042493231106822220469201572187865088,
    -24290791630211258630950445246034332688809940731559936,
    -22017804662441634671857308077036807696534642840567808,
    -19111667547082054665382206569913588491209678088306688,
    -15991035568824344943974691157428047405789595077443584,
    -13092660529742036458489066754351704243368614581764096,
    -10780889048140562216172787604534514856646772611088384,-9269469879336735463808954592153728597861633976434688,
    -8578415812167354283076546043911414653867789142458368,-8540424962025810742430386058314295428553379787309056,
    -8856718507433157428961880705387869494967016812969984,-9185882954718940714104022337664214491067996742615040,
    -9237882848194379304024242577243973184246990002716672,-8844009139664928382526968713798040002263635546079232,
    -7983189012363287546178270275431785249506490442579968,-6761781817967766934041580084126930810440810812669952,
    -5360437815071061034203417633039260348111116528779264,-3970921228915730121394384996237338895826390058270720,
    -2744944283288747737485299837588762008420527321907200,-1767984950186822836175372215346571894964659242926080,
    -1059137967580254692458868496849075269913876438712320,-588859000448952121268799053093017966080877727318016,
    -303045416635382776074173289617674484667241067446272,-143899731462865964138368337017449137459185720492032,
    -62807947081003215740676019368497118910092738035712,-25084068364112978268717046948718427441383319011328,
    -9116981365382267553204687112482219009656343232512,-2995981627674462991250637860830489547181989560320,
    -883130980725154945531751310368971793083001733120,-231253178515181984629037827988844459880397930496,
    -53143808619870121349805161834187272805578440704,-10553086885335811152670947767915007198936170496,
    -1774156542302801099647127454822472621404192768,-245536495235318494955170798801688552043184128,
    -26857676715537242119933133045089246434557952,-2176968500837120659827252859556149705310208,
    -116233620362148632165033042647224969854976,-3065999371996230366370972777441174487040],
   [0,18,27972,21328992,2789694036,194559436638,9234745562592,332889207848514,9697961833096716,
    237550849786262988,5025842600485493772,93606909558413675022,1556305415468686904040,23340752178297254629380,
    318345142590615868570728,3974492624334603392369232,45669081414902511225989088,485218692937777630204445184,
    4786257506739246647501548032,43992177896645606037623021568,378006522157463063723006773248,
    3045518090012822165656556009472,23069652605212179283179209699328,164708739984223189874807977402368,
    1110893084319116073297656016912384,7092607111404198308680630834593792,42947250252381633795518153442263040,
    247060735698434157341550763417534464,1352335414835623203503410773437448192,
    7053194371927211861772436194383364096,35095850251825506733023784459747983360,
    166795839601645926256605816831492489216,757900338075588925322363207467564793856,
    3295522797551287340822773174310811992064,13723419000497024736371244104459961237504,
    54767268904764000569100643136561014112256,209580726337483947409083162898210341519360,
    769413804374842971579599177855956194164736,2710874081674427769924213291596081358962688,
    9168860246000399124086735734780069291229184,29774456421481346093226963740167182923857920,
    92833527219964713050748445906003755062525952,277871449508321319498186158123194915189948416,
    798232207695726382206339938608869663370641408,2199544031737910269138955791553531580726116352,
    5809000195947790469097063294222732216974180352,14686386809415284701695648692273635079265189888,
    35482772178567370466756974921033484533562867712,81716035420051403069030328385402159880692826112,
    178708666272176832724607504821940289600944603136,368982290708829683984550497835629524976243048448,
    712463996616525709039210131641367505088425230336,1264978547941341531760841223371449711577624739840,
    1995378019643831026980735668068013375132692119552,2557940325655896583644288244537075758658335277056,
    1762718684731915130621972456460196667832775213056,-3524314377759431988771701833550632595456840957952,
    -20462197973041076442131700135245831277309170024448,-63852305433393389078370420853454919285803782766592,
    -161922920982590353183429604086913078814062231420928,-364798165279692555481458600756881125824738468298752,
    -755705602044243380950488192744808136096742559973376,-1464012479161915459783519838349190929922379413979136,
    -2677660402841212946690532143214963992031504271147008,-4650661569455930674091568184187639833860686424834048,
    -7699532545013560200623667980373035049785217333067776,-12181739450172744699446534704922533853033970895159296,
    -18450478515868947943582166005082624753084103716241408,
    -26784301183751450465112960546591109367930913432797184,
    -37297353255999633759957609267813008522339339779178496,
    -49845198174599369979649543665977155359488562771787776,
    -63949729413335674659362427418341285344923638451666944,
    -78770905123624543762614514639545897991601482195009536,
    -93149448424909285260629171240195788162298683815100416,
    -105731503771904461828460330637945380509811694851063808,
    -115165024430445504260736128415986898471622762586701824,
    -120333663132291521114629893020904951270843566493007872,
    -120575174469859467344662850734219666792420133144887296,
    -115826001159874836340222038973039359191733973593096192,
    -106646738523912330779182583110285302911274552756535296,
    -94113340869121973972881804341630312803792322425782272,
    -79598010088713515847130079820293780834545235688161280,
    -64498454183670553527777490709863557234024719610544128,
    -49991102446510385621109367937657571900708205218496512,
    -36874917110597134230293609976351152719095136172113920,
    -25539519094966233487689300640207445396463244447580160,
    -16046625143920007414499833604253819297185507299033088,-8275294964281978519786678614396490809912016672653312,
    -2065146956613515088793399910116407653412649908043776,2696349855818976799399372536122682862906337604403200,
    6063159081723945748127322832602580653332860483141632,8079427325735921596408677669415546055424542144200704,
    8846247301596035057221813349115252879389673476063232,8563917735176548612841663465738113292487911911981056,
    7526666668465231838386313765937977016873861601296384,6074114815761572829818266843346215271328420540186624,
    4524114672882060722167921131862831865415793467457536,3116308274595108025150359766194129928376600110301184,
    1985758520644357015135894079021680729662422519906304,1169519624098869152149022700704358019575740557688832,
    635489071936895930575281379700182864541768793194496,317765676174410225199441723104924981111415115874304,
    145727849769680037725125242716250724352673278066688,61036369271010615529533244124492752417117345677312,
    23227595038805267214851490161046190192877251854336,7980909067506758671274875988873096641109047640064,
    2456859137258598630651084524443366481284483252224,671184474472018482818104609208088698608775331840,
    160780113831509088117118625580109424144500654080,33256474519529982950301650677244538431194791936,
    5820483723171841535197148050502965497906069504,838234541879593171803485324368404488342470656,
    95382177053795577365111648464327920328900608,8041174075481412784612346394876359133364224,
    446517830259713894917600039609855194955776,12250165209153784684681485867543655612416])
private def brow9 : Pair :=
  ([0,0,0,7085772,1154676924,94995300096,5283609060744,224078232778524,7731556009274988,225665316770999724,
    5711739058099988532,127457837137131708384,2537146666454007321864,45453503873078428239972,
    738200498725694984195988,10936161375217407478150344,148606098175688741885236608,1861478677364365250569172448,
    21592618689698914403653754112,232906834827882740588323478400,2344951327380859997490744997632,
    22113485811020879935118867764224,195934867439731234377978225263616,1635795873950982854296201980659712,
    12901001857390948843813721076891648,96338767075272896672037900920168448,682606382693096187018176595219873792,
    4597806612994890062350456159610241024,29490460645668422366523744580972511232,
    180397443870287730470456436125833887744,1053901844137122376591854899559999995904,
    5887571284470330050193285373634762244096,31487049456711476895935363029068951846912,
    161374388111199266711042776055861571747840,793321538861485337234276072943277119111168,
    3744060792680978375779313994097054275600384,16976477017768050439443198163809639006732288,
    74005296150674012673994823528013250877718528,310354095299879174957898755891006064543399936,
    1252769484093204142045572200906594843992522752,4869841050078540691301508383802111317784920064,
    18237729448490866686709999395975794600378892288,65825255226566196897006469335288870128358260736,
    229035823126571714139599864441476088367755034624,768412672082417302142802508737692611213994754048,
    2486119301112484920799964408509669941183705513984,7757157650008527641482208450635779810525519544320,
    23340397225540979698693567779902489712908310675456,67710707840607292204594314049840994721806004781056,
    189323167716582638990157120484184705772362945003520,509941427478671029038101724591817551260424591114240,
    1322133081024076312926088847164781285304836737204224,3296073227573958907145185207670689567228121994756096,
    7888965503773564407440405396626718685197032281341952,18088377406241978901988810775598850606335920789520384,
    39606472423518591748694668119114275420979162343538688,82427029407423581518314140279169996991650365756669952,
    161840190301045211667159359999605143883692965716033536,
    296052497064023751477221371205557905716365388389810176,
    492781169913927063787752953990153887443842378602905600,
    707694357861649256409422218140330651926101753017139200,
    739887289361266266712068639763851458014610192502620160,-180106661567579584275121565348230286594561582039040,
    -2960176066083547825816190920528154379158497031872315392,
    -11323858198213741073539993757253957970252109100399722496,
    -31538141947061706749528139813765992523713722764761235456,
    -75787126102097708008372501341404280102363577045192015872,
    -165716098586290875236508380970009969741608455527443988480,
    -337602180212276137009934889070993938184998521986351104000,
    -648879666907557276748433901208031987581630240080210690048,
    -1185399143112294724026371506238915733608050953212972236800,
    -2068024912810368253845448849145587546073539837886686298112,
    -3456253618211304791504522437167343022265548848327173341184,
    -5545711743131100033423919630624003493466789135290782973952,
    -8556052689817851053331546005760825986704036653475848781824,
    -12706395985255325661728483344318054478321052339885702119424,
    -18177423488253821359868810827850547214138761671998187765760,
    -25062654794877920983092732745218934383897139466552557436928,
    -33315817890183578925673251813673463234078238703107516137472,
    -42705522447937509571681988258611964656681433694805671542784,
    -52791036898495169841330012250395735664866969763159423844352,
    -62932205340549477021884057517945888108755086013176655904768,
    -72341370807032687678854322592773020039709245738836106936320,
    -80175866415026629771745960713860980586538372414753065664512,
    -85658162220138363707672088790023779082621922273026461663232,
    -88200530086563345843095298390675029734794481694953476980736,
    -87505989561550346270968874562655693035644385078669792509952,
    -83620161274988465023001667370837175523126233512714879107072,
    -76919828849220799609382154231616568177360343396166454476800,
    -68040677854516750264611801831670003042397739625937387913216,
    -57763471135428397422693961888888581702488444171865286508544,
    -46888808969359251043464637675691628298555574257129271328768,
    -36131439080106950771803215210222428826608251401724256845824,
    -26055503215264216234875148130320216800986586736406745317376,
    -17056075874682708060468738536680755632273632952323204448256,
    -9376504818387715841339774946465528587528269999886309523456,
    -3141774321798285929054517471262428788143759300636270657536,
    1611463625605134503151614248913670794592744717761069973504,
    4918881615049388928435777035236018385005427163007486525440,
    6885468355077820005760212810758007954654786400806311559168,
    7685841072515865170308641615274507273644360958898117541888,
    7556506878380082193940959092129897759589306926239028609024,
    6773869782489385792459514068003350106137541358119469187072,
    5620195345717661931860350192379697060596095267851995185152,
    4346586292561913128714478462441945794764647786060797968384,
    3143949982481504301459606371599832411919109035548045475840,
    2129616393931483766619462649277343895641490539976882913280,
    1351034284361563617105546910192465148472871621331892830208,
    802155758762608207818861792062042657060338710466038595584,
    445144451332738766414588172043355221028434172455510081536,
    230457418458264471969566601062627450818960774443300814848,
    111048711287103977570936049390895139008729114598782795776,
    49663587621616708382024905371734522819485212572003598336,
    20544554727659922244361585032814995761266938376192262144,
    7829840232721285896863148081348333162655439764397752320,
    2736237873723747432748323628109668783142526757480955904,
    871896718226826061091538042371130158592106376491696128,
    251639995909616547303897200405520387404645741900070912,65251770444895964699213826520116041060902397760503808,
    15052828885000815088480209056063040598046293427748864,3051586248246185934988763493502619773231922380013568,
    535210371874262979465291802396318706893580509642752,79560194178965213875821619587255867318015136628736,
    9746039616525233295390050357278912691322753122304,944500304823805999638127172287601531777590493184,
    67886543819141064402689863960336983057449877504,3216632493686595161189151612797628620029820928,
    75350000566179357483933026978394304193495040],
   [0,18,53622,65540160,9842367672,777766914054,41873935548762,1719376343199342,57330365816064546,
    1614189873488752764,39383895764639660292,847700867994720065586,16304677310099145751182,
    282961644229450581021108,4464789368655787993473156,64456247018493341006088888,855971636830790658556314816,
    10506108510165225066680280096,119688982602759091081943599104,1270460585151560361168531722880,
    12608868281376285087822606230784,117375460845425616022881291389952,1027829869178638839257560682953728,
    8488928497739243940638478013888512,66284969786021375347978117849817088,490407311513975479493254635411136512,
    3444624240430732416219637067006803968,23012022569828878816512775864252858368,
    146456709406343436945335623224675729408,889311264340060196866264257983892160512,
    5159145149623898159774983283886049198080,28629700962554558521183764780071108739072,
    152145044117698998387349181042122662346752,775073733972526347576128383385500869722112,
    3788558045692905413464568369681478073712640,17783390596979487474652533478004017122508800,
    80222106124187635717183352738759120737271808,348023848499523970233957027397253207238377472,
    1452864488851806014015684251410527590167871488,5839536926054818386252943377524978816001245184,
    22608720376018233483626404576005366134832365568,84352141769871822707732846218434095076945690624,
    303380655437056430594169595036586419651602284544,1052131688821811013229394604803058836276451999744,
    3519082374690926967847639965553031003242915430400,11353181609241983608288093843308398065179772846080,
    35330290350383381638503435173707358610748310814720,106044005076264222221158522497357934392759570923520,
    306936997258845374956811378080560814010680007983104,856420707017771144381680688838991016418019633004544,
    2302342419910213058711790683179135688516156283420672,5958862621361460763434149799453186780372375215013888,
    14831807261821087567908614751136004604437767127040000,35448285503638532687806021511951003799431712243449856,
    81174676060638917898564992428623772257382397443571712,177541523298993383371300086314140947328920929056063488,
    369132971556900924945159258583501315351124645146263552,
    724178098943152018610355542241712388130036975132475392,
    1323853939545314199746358974407621040462800119272570880,
    2202444227707433181484580198176923687812937721722175488,
    3161878889121581060298194560058516000643602089670344704,
    3305168886331632338786863625458233039850233872026435584,-136319821569922109936191197311783796111253520252928,
    -13221133617117977874697533734150197347717102896752361472,
    -50590518218166877575192120441875541685363681349465014272,
    -140956178628836532574974362629950133432889061137430085632,
    -338904088908637137538418311870023982237553655010276933632,
    -741551202768878868227712196749649879748910043451476672512,
    -1511954862174682884285833831783754233639770265671220330496,
    -2908821976700644100175746790525634492218798227152038789120,
    -5319853486946322136706953667441389828860385465470352883712,
    -9292585255738208925615541260021161322451167466829912211456,
    -15552400583675272212382295768139308476777522534866625757184,
    -24993557482338177569938361847234425905495791922902969876480,
    -38627335227652345722497007601534917267645185582685726179328,
    -57473879066779306257304539798877344961746459689288296562688,
    -82392814235687368548298165342860974205407483834818319351808,
    -113862689049103032976194236473199646096718772901458957303808,
    -151738930004966446243073248791881642516538514195999705006080,
    -195039551554500429681435580147910580692046645834567030669312,
    -241820392328361518552132890416506964372153779270313308061696,
    -289199817037860019757884939225232813619357536636284239347712,
    -333571876126307262002012990662668033391503874520824468733952,
    -371007666798390660968193224556069879164832248472533999812608,
    -397795058479421880824278341555929782769182133044698515767296,
    -411021069491353272090353938763636973106388456657321384214528,
    -409075001815118508025201970649049371625119453079672140595200,
    -391955875812452936729451005604388740494256156629550237745152,
    -361307054991044508081783522207006262448965983933879432511488,
    -320164562969845257300264298806669896541600872499039386468352,
    -272474428097894920481458716926174751213414288281952571097088,
    -222486904823266437543355077467056436645166750901475425124352,
    -174155982045768409615481610868130682110812355846500150935552,
    -130657499668876996725973656582917333865408183091041480474624,
    -94097413243747631643149495004877667915201508272471109795840,
    -65430025912249662585547741731441676732008034545189273993216,
    -44561102960521839210260700755586725795650266441937739317248,
    -30582845495073547660240600671348175383677719323820311969792,
    -22078021762285934346908244594832353272663479347553612333056,
    -17434128453958808554680571415164615604767267776668463267840,
    -15118906456810495554647033494191148805658354284031243190272,
    -13881985232658722964780830059150018945842614859145634906112,
    -12863077703977162571990811535632017316356263362920215216128,
    -11605020969900178282738194124369394723877457114299686191104,
    -9988251506597981676212883936433936277944003442965173239808,
    -8117746305562367112061302293801940925378240117882358857728,
    -6199315759856390804589468818985447998577788384834872147968,
    -4437259398359414451057641626581603183323908288973811744768,
    -2972004970381432841582519911149116067978620420333204668416,
    -1860121742789235786449097888944518517830246690936017911808,
    -1086249593628839971483797329102531165365399194507877023744,
    -590780651989124594870078570033279690230280716806298533888,
    -298589106256430879897421221613337556871740480529270571008,
    -139866841823139415061595827208748452345235460881825923072,
    -60528342169538700955273006214080479627872514968534384640,
    -24107179846787740690691162349776206339482023893508554752,
    -8796285813905179366191204609705966918379472602980679680,
    -2924519689833031605701201836292946983072562716816179200,
    -880185243335640732167002766515074946888083828948074496,
    -237913382336857671327038614571456125695948789771141120,
    -57196328042083505659930816788493706191138126685011968,
    -12082372892849976824440928494786281598536351863537664,-2208211333926453121484418313281881186031474359402496,
    -342115741019072103477613092988587307309837836091392,-43691488721101336744052765565909221100995324411904,
    -4416246719975579202108605900137948127623693467648,-331262975532469886705194960300192356100032430080,
    -16392759936719762441142284765577490506593599488,-401413413573551216547642928907670507107647488])
private def brow10 : Pair :=
  ([0,0,0,21257532,3825747720,350871636276,21981429083160,1060137332847108,41898848944147848,1406531720928303432,
    40992867179703038016,1052339250642864908724,24048401862221585458344,493411950885384506914452,
    9156580277577315759550152,154713879995583061088789868,2394442109325493859789723400,
    34129508576088134056583334096,450255944217689537874297873696,5522567492081669954628013578432,
    63231368421711979826817342576768,678291183472592937663368129640960,6839328911915805046171241976013824,
    65013142615339702434591649430486016,584151654273978034034676154309257216,
    4972985099305177606567794928635162624,40197873577722028124284530161968177152,
    309114646455082421548618757484784680960,2265283611202376721528962184924041379840,
    15845184451056504211946559010821913509888,105941641116854645237467334935200502775808,
    677951813262180531753847100079527348404224,4157317143539030645140372144352049072439296,
    24456030285381945285827730355187667761627136,138151279228500924808626588697932164858118144,
    750106418952917797941116185597962783698190336,3917970705337897958804783292390135325463150592,
    19702085390612967405176517426882659479336255488,95453430859870542084540055996378687581506764800,
    445851110444409423618908318811303505167686565888,2008973339594020952068933661033181660855807246336,
    8737537706261332569414607300961974197340927426560,36699268149168373886679143268650827696328423768064,
    148929576191945065362801538857019300258993831673856,584171870381863807471989948212978407791139215114240,
    2215626723053266005454140620038867209334205272031232,8128078651833522330350818163542652615540951847272448,
    28849082851714930080915326977707282598429742604484608,99088630605741516773493616362454560910887478250962944,
    329408080994436943499875420571225395819587145316696064,
    1060005678153972134475785741840289306343240323852926976,
    3301883965869623010747959622895201194159646520157143040,
    9955858235516638293127126680697204832452251799101898752,
    29053923010514420713333488914024828037186052989709713408,
    82042928376624725572867182948871904817219401202693832704,
    224096126236944288670938168258925635614160021886183931904,
    591783094242815956609405382268849469660904665043089489920,
    1509787818922527650525826849667160408808854432090205192192,
    3717643130147410719327926306072009638235650270263961976832,
    8823294057048209260955774771586145808478774230565003460608,
    20146033472647384877273770710770853264243423571589248057344,
    44135622850128415072607160217820491218865002314320173858816,
    92415501124104085794297184458458741362727043974290017878016,
    183860788730368302315147546835024534174563712040376723308544,
    344242198109744831829767050542718745738497098242568757444608,
    596358085322561181410371763657948734575763016297038951219200,
    923537274364736427848285663031795599269735776480658666291200,
    1169466604495906882962033219939620946903713841739067805401088,
    800876743545095468227194018361492515899418796686380982337536,
    -1601794090775268201010857852392349176428122177896175554789376,
    -9355782352621697442871669157138820619839557759518702017970176,
    -29553190584306317067877534208246754435688077229571340446466048,
    -76333632594564312851030282051791773964275360938148031050547200,
    -176251365181576465467073689826941540971521011698374504687337472,
    -376545626764399084368745793126192299187890051627985972181860352,
    -757066171604729607835941449304730379887612595877503165905502208,
    -1446235706541391568870120002627288422351762951943339505841340416,
    -2640585625568635655269385839623869457113238608492198914217213952,
    -4625963491739492951528186616808569079996273952084169663260393472,
    -7796497155777124726057983861354187382834078915301952613838225408,
    -12665069193364920987368559074274803701658048391806789023967477760,
    -19856987340203342022020027938444575313203195889256171791315894272,
    -30077633334912253035591542178576383953311671929028548729384206336,
    -44046207923692084038121134088937513467528326904748019629797933056,
    -62392183865689032732347972298095209675347749898105733012147666944,
    -85519031552866926115579855655712265658829597430980024408131764224,
    -113450398717456717792014850231648286554751066344490486874966589440,
    -145685051107229291931139207756389721720904041028119659351185031168,
    -181095174222216702695162015007548426494108425709027510900645429248,
    -217904328580468695007339271562178756373456838045291952596735492096,
    -253773509344467792000034946831347132765874602485817416279165763584,
    -286005705070863346882140318328671334379478593056708416609252802560,
    -311853655238511770989511437472265495733025125596627736734059200512,
    -328888011016245589877133157026437121021414712268989626873519538176,
    -335361616658485690865964894411773158340951330518443703861235417088,
    -330497539452628405305560520373624939625846529482550623296737509376,
    -314638039355519132130637017873519038018518439767969204334908932096,
    -289218046294905327119289929550420318453167384864055962732637192192,
    -256563704466404217913208471772963014738912075732727546866734989312,
    -219554327458708948651851516961963185632845616043824865733962104832,
    -181214430161003538311916540091172337626517965143936723612386459648,
    -144314076855439751368278006016323297789581034139062754372189421568,
    -111048546822950061975362845391948279216284467974967618876834054144,
    -82845690727769347357899971713130783041934658597047360484626399232,
    -60318573981270987127271669741833139958390282433123810165087272960,
    -43350433714829980605053916718144039307757121278020065515754487808,
    -31275535359639457665121909850601960954360253258811910959614918656,
    -23107172098343272496056228410431422208979494725602707798451290112,
    -17763551776965756392540018953629690566388353848585740330165338112,
    -14251795455604351909361928124588890175820863833931723396180082688,
    -11786192323922339281315428940724841202818571209564172666294763520,
    -9834922587052821843138394133545104575244775742397163620167319552,
    -8105455267829557311254598451921806101251895062363452382931582976,
    -6489430670813281341529853901269949720831608820870110894949924864,
    -4991366090193144283967466437895611286305892113205543505351409664,
    -3662340721401460477450393599611717450899321302851741651438665728,
    -2552115496260513272454228829285344026330599901494174946426880000,
    -1684089790948754444773688923403189990803986998104103124719370240,
    -1050038984647649629852633400612065101549230331682625663054905344,
    -617466182698176722927547632526957017230374833251689832837545984,
    -341827993251559467755180331914698933728579638810368572968140800,
    -177813751305063210607802350085769077719539183338944673083293696,
    -86731133286607048692650843639276968298988564893094186816897024,
    -39573460496836544660358886522299445528139677425903655987445760,
    -16844944475095152874406835672959712808912700249458821751111680,
    -6668216783545148206339946892716982250585076212426936732876800,
    -2445965814366439856892489446397921189308722521983740557656064,
    -827876295029760364165495478316414529984756897484174769782784,
    -257291464975275275116756525218850491525622654671742260215808,
    -73001135559580441974061867462749444057674936949036363546624,
    -18780829899525534381880514123487113041696043827624799109120,
    -4345372396209293079077686026928103022676984619592925052928,
    -895239612260411320553763970419705399682588029751293640704,
    -162211516937858099082603133370789042716890398567310557184,
    -25446391050431247854439223102923601905479253212472016896,
    -3385436267141432409696643561922988093908672315073232896,
    -371358663136744477186712873918574970006702855186022400,
    -32240303528521426883401398307657615355770504313044992,-2076591047887593098309935589229310768435624830566400,
    -88191386237697633158590073779159903393729430421504,-1851801613914423889525138071021018419859334103040],
   [0,18,104616,203832378,34445517048,3044269377558,184130523762768,8548227288465408,324177014317454352,
    10426634188533956646,291331825418246308272,7187029675742638268802,158373946721918671257456,
    3145442595321622579693074,56719450105526702072540664,934484684409404372968084692,
    14145638249606830394801557896,197722689850398842706108764880,2563538773455974714538508403040,
    30956743064155746853829946340800,349477803168150573321238129910400,3700828180562634042064070687101440,
    36874113420675062305665951415805952,346649596219245236612937427287530496,
    3082448909610592672521258815683368960,25985099291420640458782564249741701120,
    208099643189637247681907043586510184448,1586168671979027653039474212338796625920,
    11526494729026126389414203989228559007744,79981179218989394951889157839642174357504,
    530682632059394428374781290657948855828480,3371317383683881905732824477658422391078912,
    20530336218738164261244337968180241895522304,119976360947555860488910264268373843552239616,
    673490984433547674788404359079631659147984896,3634987665675390660044347391129955211621171200,
    18878873211000228217360237363871676294085214208,94425439407788777568634175766850422046627725312,
    455148071888326772633734808590684452795117993984,2115694531363927542212439454687431724606175576064,
    9489688251251989331400203647118009641884532604928,41095032196309760022108510541271361195665742888960,
    171902884937293591193234308701785493829185378975744,694913159451646311732911084295721489210204722561024,
    2715863035282582512120066474021566819835964192456704,10265285004223345389489386503625740926143525749260288,
    37536610848867922522142685134715369750298464331235328,132823142536361579121834301877941646023852635375796224,
    454902756526000827519136418105909246052263652313006080,
    1508194321219672037670483782251081437045823570981158912,
    4840966130032865216300369382543774990601356541584998400,
    15043760576765214860773624005328158407349398873724420096,
    45259707463951827994135409719726593573357032235570561024,
    131808040030489345710566815104327167841384186638027980800,
    371489201833165917248204923487233513064236172767213387776,
    1012906910679020949475513374035964196827334001440264814592,
    2670475906909566047986549444417068569586934327363132981248,
    6802874239570822743182730168009088454409286773657487540224,
    16728344768653353076438680975215898145575435159869797171200,
    39653548851888738607820157551078027578248013001195759075328,
    90440559293527856919913141833794095037710441504229874991104,
    197943307010646112001256864674380795460880808514385201856512,
    414122649343047974491218644575900219140459224516799850610688,
    823303415772299642925092741492702900884033874024605497163776,
    1540547085812133029084902763417722683556972198669234829524992,
    2667540240453819082908577054573557578170185640895701340651520,
    4129560572507609897079965815800742293403732753980891196293120,
    5227996121704069483205939844819361479279509452552459366957056,
    3579860075569783920041045310918166588219761318750569329852416,
    -7159713956828655940085552879759727747628517222465920391184384,
    -41823953584526866888466219029100784410832611414146132526235648,
    -132145902244123659582920946563110828526398133574709252800380928,
    -341445087550909348104727415150770097007891562154623739866644480,
    -788760059573174539858149505244684959814834205730701659338702848,
    -1686125553940723936141442965665647969325275398152960322371059712,
    -3392493600979197126250430768267687312199598633633156581524766720,
    -6486208705213801990285366170189090597156015857113584812263735296,
    -11854229838806861888971415086021978041507655242234032070649184256,
    -20789886516712290041500045058992541366779109400096228110078312448,
    -35081885006452366208587443001677568182939864875811907393535606784,
    -57066630681563311736890726864443183883310762194542518053380292608,
    -89606242634293970203658104724346860100145250430217598761131048960,
    -135949925556418317045310582240657907208957247046181740905519644672,
    -199441514549554620324456569506015511438473584779733541787849981952,
    -283055350879831173596488082844954105914579457936807371293178462208,
    -388777876684912765098329729249790616201049195420736972565688352768,
    -516900331321742511833304372547788958924692083052574560361308487680,
    -665339407931554882598153218521416570605417699515363395092774649856,
    -829142808009162565142831823451025468754080983301142197011507838976,
    -1000348010124221574957116253095869505242185292266180516561605885952,
    -1168331067931897336476791412914230779889119888696871463366015582208,
    -1320703310605327947401570473370725391124871884762501747022057439232,
    -1444697451193847649132910745933089521543630187196485716862228758528,
    -1528856166007722936275855384377777802340639074109340620455430586368,
    -1564731304906488320735877963222214465037820001656661232745361440768,
    -1548256037111855618354632831793367323699402321697721812169676292096,
    -1480488221882331901589693633761243754180467553181329394710322610176,
    -1367541078096935498348363918375483871021110939154827229383293403136,
    -1219690876213797411631004721098794078860297080446562259314707267584,
    -1049835268965369270208872841723139680182818838743864835083058806784,
    -871618719723946290042006744486416329273418763326122273225404579840,
    -697603232026915726134876716281776185199200363413435358715291107328,
    -537827847071223339638104799213619946798968357307419382993593040896,
    -398983191002692049004699824194992133173918508796184414361044910080,
    -284265569372038192193360775900089729556053573759875936602493550592,
    -193816875431393329578099807350030172478759725085781401788689154048,
    -125544295613685344718699646590084200909845842055591807523443703808,
    -76071380521403925692029047560628670927690663015153794060468092928,
    -41599684430187175839261366446459917217081361500746333513297428480,
    -18537444419976662061166339410309317698979040581345399791637495808,
    -3847106572287838091211738655519623285907540366040456279667769344,
    4854052167952149083133581369069444737701500925932814474839851008,
    9357001954382111268940953479936813442190045568739669136593911808,
    10994560182303387157313604668911021862946360504839455472583966720,
    10773019468980307327459680327602370507954960549920938884467785728,
    9464410532028908776222514976258379497302836020973548658671747072,
    7654993932414622256323487073522168244672694626445754406621151232,
    5765711341953135207355552110736530571614662543321687278623916032,
    4065098234964007631183133439097068578035998070406249250660810752,
    2688799281936112646497562609241659994195629736331835184336863232,
    1669480352213777549034553519304194776289785638657134457335578624,
    972725778263290237989943745974407013675770293224409269926887424,
    531315294958694229999811538879190550724279252460311961736839168,
    271650824135771972046323286342771258653038779151100601704644608,
    129751558464915604708601852748699907637544341531696956541239296,
    57757480096019894889287258645432548387317139691770618765639680,
    23891500706270678955029585993682747933163695484912779525095424,
    9152403909912352068353133207731995370394819258110078380670976,
    3233984205425401379444685308237512768599827596255526821822464,
    1049048652477290382047357705209461357226883912426423825989632,
    310653736441545262844053977947889254951451901935048770715648,
    83422440226638485493367372545533493915276744832251322171392,
    20152288197465737701504577152579424339187641338310128828416,
    4336480288832968989038519063795271905008544027792539385856,
    821139106362049689931623122289836033823219313549944815616,
    134710838080687214411750881495938569131764324059641282560,
    18759005993944184341906062799911193004950935570783141888,
    2156080316816607148562158679473433028655083301889900544,
    196377383755210503981161380906110292266712482610937856,13289399100456665854058353582893455413790487236050944,
    594006871614785362280620847063918443836493258555392,13153514735978126263833163494446547176903392886784])
private def brow11 : Pair :=
  ([0,0,0,63772812,12562027668,1277107368516,89906125912452,4927931444760012,222848252271059724,
    8576521055748277920,286121029135882969656,8379529250655853170612,217629502206850201172220,
    5057054236146300654115188,105987334200918182174197764,2018240212568780466616434228,
    35151528036269090534378349060,563341287659744895105175164360,8351933995861170666024346377696,
    115098891244931132436981141035424,1480729019459924624466637137553344,17850363405992336155774177667639808,
    202325378193139540145708948433334272,2162670238938260116080513653823074304,
    21859077636972208558929119422246659072,209419976197858809553845206429114652672,
    1905840438582421869687535856753684717568,16507557760202271947844356913622032113664,
    136324240360769938393996766581567292817408,1075113347166808495509137327446695479672832,
    8108918102600353117244814270935214930001920,58571017919794729834839259384532772630822912,
    405649473969995082216137566954585040049930240,2696889065108145826271804385427200581700157440,
    17229712720198357093481208244308654188799197184,105881786996822129928499660416337792753219928064,
    626452349921471722969706167543975787696763174912,3571462142967756244168912839986827507506912165888,
    19635300091515919203636453562764622197518550171648,104179246892417453506992553805170777093581884620800,
    533794110298027507636119121619030234953931613536256,2642964444274963489063336996249758037269071775399936,
    12652910952755385840531759985464714939285437285400576,58601574488762381725531176536980747231411491884236800,
    262704956451240390943643742187024447804128577613463552,
    1140435856123282738286080621009012493665940536572248064,
    4796275363203451377738464307958705228253373530187497472,
    19549651491857741473876706449899468180117134304557924352,
    77255760162003039655572321613693314295910057220589486080,
    296086984531295139719144088115738729477829617179087077376,
    1100850543003255617239029275733946512344778695729209147392,
    3971605662389888999676050103029844655014289807210734157824,
    13906709792368472667339045114122675254092994444239600353280,
    47269165886378763063408189375191604730913354862346245242880,
    155985230542985365469877422615685297860514427909437306961920,
    499779299284934308588605869181473777857332895107421455777792,
    1554812975412586242091611938758425579940068057669643832131584,
    4696507895031627402820262283034029312723297098825969373806592,
    13773155792488859510623001518059903024367927942373705961701376,
    39209007132679948533063725368717784027144956597840695533764608,
    108324440864480593766918205160200968806732374861574256669491200,
    290337289897111513977155489640924410286338247333454204788277248,
    754577753650694572950618802738512116903775060705417659808743424,
    1900395676646123925121384034388485615807111728863715678387961856,
    4633808257488843827757788809742012198070170868908007325949755392,
    10926143103059171643436882967469521094534551001394822397363748864,
    24872690724920164469253137705911292921754598597021658707251953664,
    54540990376465380262899982869818041165736433512885148414224891904,
    114832673297724848046055716250822399526263840860640324907427692544,
    231031796168325951347582985406095089685917187064165336156741828608,
    440853375520967414769535571306330976125703885278415994706196430848,
    787889486393724521915055471152451198855192842149199079990179659776,
    1287974098682171185095365282404187602020610113150152893690602848256,
    1826050892829058383758253123562049062212092346845558828391582400512,
    1894561323644281920432273809253423795476144710688223594700408356864,
    8110683534375087185162959473499205136180805650783245973848064,
    -7578217137916483348141551514090168162387954932008780348669867065344,
    -29216781125420958520068150012761270277792688135140421235851225202688,
    -82430337792129381762224851580317652955135959157858361561300145799168,
    -201699818580920829764992122611087277446194402658209983486290288443392,
    -451434241414048678430214917142469911706186214358656823426586282819584,
    -946307111995209546572621217597048042890170546046131830366271212355584,
    -1881420017894010237870166355261023040919947575927572573408088194809856,
    -3574400156800287021869742601529395715033803956565407925027839770886144,
    -6520227329206500736599491796739466067834781245954837863779224099225600,
    -11456887537581488488168188487753127196063899208557606345018507142365184,
    -19435585903994659103708289191317469204556497812664347792391360948994048,
    -31883315559097600098126921776546359031255881488306327592404152009883648,
    -50638799079161634592474411454049052476883006349549292534403375841673216,
    -77936751312213866582779869646274680328144492428355248377438320386375680,
    -116312437669979632593078965621249883115437299233072250932359953821728768,
    -168401480612287057358007023573106518453329387585792286833700209397071872,
    -236621377618323637697957590635165252329166801114811253093880942204813312,
    -322742419675766500178915308494784456293044470810616169579165965170507776,
    -427385230473190918122729630916230550941136512401089954155997724569239552,
    -549515157062173607400713437146659550541749200169580254719593663093014528,
    -686032079540220015491424843349224065348872633782404103836330767310389248,
    -831567793445076462958643706513287724044700568864335440416938283222695936,
    -978592683786308906147216298503444596905307050797953182168728258111078400,
    -1117893986912662790265665511778516971085261679641960215205453346264580096,
    -1239422011568105090882007879739811335575195729212716488990901386099032064,
    -1333419634026620920052758561136886589703772009449102683544607072247087104,
    -1391673062884511939850042160401372412472786451724936652502626601554411520,
    -1408670198410495490057338356849870446851105119333685462453790124181291008,
    -1382445272264265275214496388515702997920843250027958946339813401707937792,
    -1314933062740941660050330136946860604237133069575586012493289054852349952,
    -1211746689368175627371277114387752402483807325425785030812102527362793472,
    -1081409493557599423003913366308331047295116947873718429261325562166640640,
    -934184478130997260843434662910796644333552995703826176381336375540056064,
    -780724528009990868513761235638791508557622456949617148005998596500488192,
    -630792462398132974503334043014504937973506487593033114869330629334401024,
    -492266756135918584841434272528983207419818320016770378153464647521402880,
    -370568406019620389234887599935890930753856418058027599182782450347540480,
    -268541509147640951894874270921781013774587788482812454839206884155588608,
    -186723597562208665288950219024938962544226991454123842362632864966639616,
    -123875595841813508645420319217089864269162140178315010188209706936303616,
    -77617564573466554398381971143418205313165743647590250085420143342518272,
    -45033281393279981649081446006801790863140631632435686437559336028864512,
    -23151077320578983875058073866261981206604352775515522457944331319771136,
    -9261951305381428939502942135413929927787393430203611722615270802456576,
    -1082232689002058727166364370468716983515742200084529972332505432326144,
    3203136115725616589996557098628818170456652940799493511051650652962816,
    4971266430488086828103255137669878529527327111243761937146780848226304,
    5226112719429212362944683644943843514784058844652929718177043079757824,
    4670599774694017688441116048434748284969505928401154492542632069169152,
    3772748687355386047147501427754238339552556840805489332143118434172928,
    2822012538855177398155564253913406330740559441780726519237095003783168,
    1976603034016194903300222682189869984550826066214553322692599909187584,
    1303401384671865593053006722780544363027288532435965973441995616550912,
    811164137549678155157345329824966438255031777205162218618565393645568,
    476847218126781976325440502659889547147051461669707620218858530406400,
    264745239408867757143933207825378877807449046110558431326368039960576,
    138709767362459623419345772645243379097852449461723318299341686308864,
    68494452081199414488700797501547227365001791776016855602522755170304,
    31822778054006689552747101323460743780186682323015842742131130105856,
    13882282951712124568401910697981511113634957381791392464163439640576,
    5672464700653535612622381449050134300841462502136744712689395171328,
    2164970542264850815296319180967354860660277400651378477883170226176,
    769303618478839914741448815272847983658958521478074432525491503104,
    253567433681035158600775036178031531111986956716201723812131110912,
    77192261479031212654387969270703532178708682266468172065734131712,
    21595971269363404807906331457944207536921768597701350597496668160,
    5520205796982828004043800967841083417539845324728082012800286720,
    1280334814763192082483274608843428044469282529476322091006427136,
    267231553313021175938089074615018166445768402095458609398808576,
    49691481406256509263340421132934293329309009008698934241001472,
    8130062874733320405972853648230688068405841976290330873430016,
    1151993467683671331043769520289162008757664077037971231997952,
    138466088007299398608847436056523482181892800390663013138432,
    13723603325062185407086940892827141973906160455787581800448,
    1076468657854637171438773748142387551362049721612575440896,
    62631568502637135104727043951397338566584237635437330432,
    2401807988579834598482999245050827005272170086061309952,45509876463560881508969793233412548686462994916311040],
   [0,18,206298,638691102,119558810862,11709982638630,791460473463054,41420238450069384,1782569187076876344,
    65301012451677758094,2079906874221017772126,58424964055052094640710,1462796808016698337785318,
    32926989519082893320521650,671349573339657128185792554,12481523967451011488567523396,
    212871250746998157258868822596,3348524208019947440842426016376,48820644823689547517571171425280,
    662647509539221012167033449544672,8406454904454299323143186037323072,100032630501957547974116514986391552,
    1120105135281608406379542382074109440,11836230432252079683827861195878637568,
    118339550662148936402849241370336687104,1122075814334744843164781479344665511936,
    10111293930109966682973388697868717735936,86758927100187393904919315433246478639104,
    710067476897272724608650478551866050756608,5552027706658063180518671191064544536100864,
    41533637778459547559276109828093567089639424,297661341383950970714523473412351675544633344,
    2046211742995339841367429853698702929138810880,13507491110359882762891109563669708309057241088,
    85713273468623773994488609520072292239891496960,523348096168759562726788108489321147146279321600,
    3077456977122387191254289760116607664958811930624,17442713007207398668492477396142960915471602286592,
    95365939833709585850490319597607890043627466915840,503318365172803392545685983350960035911323543928832,
    2565982262766762629742324690148491750417483624873984,12644353478684735122190636491125179731371748396892160,
    60259175073666896798512823714144768403648233298984960,277885924638043898777464264644739041491379029192736768,
    1240630881900876442224355672076146135105750220754911232,
    5364762098977676090779958785138440400889691648269746176,
    22478805609131010963231502859037115330340305450064412672,
    91301559938795030007747826930323323125064133731250339840,
    359597967018993442524351035577677515652055651525026906112,
    1373810518590736156686838324093552356445540794605154336768,
    5092466016556464794207577289144789691965670626373293572096,
    18320047775948082667941997129344639524779253609525585903616,
    63975189839311654886448028682884888113401125980399212691456,
    216898032317547581142256210138280993424884497843555657580544,
    714024885038488199497399068088897123830468868078547408781312,
    2282549200716242180497920751153036046213409874427018439819264,
    7085820211324698671931487065880789062759299860644420667834368,
    21360606567561164232605645623451407064957290590867349504524288,
    62524972867551019962092052733444814088968127499541307369455616,
    177681015279874426546426803486481470219941913322895279583657984,
    490082395397477375935543192200509909940666046057766221554647040,
    1311547707785372828473689316495177748245253394995242767514337280,
    3403877996709699209317503239587856502583798808748390213526487040,
    8561538870093506899479995851741910572460017297358616754800033792,
    20851238695976443620174426065996794060501742843411709996853886976,
    49112727492256894861797392048827832476353752044377617754734198784,
    111694021610309449844907147315301055549889477536148669443981967360,
    244712480635667402060444290140910500085467438087481878427704754176,
    514837145754804366234028226466750233927804242102813074438569852928,
    1035123787840257347088978708829350821444891703324689359520284016640,
    1974127637357905873732948351905638809985505155764248938980873076736,
    3526556894089927975909338201053969093086536867787144575682250539008,
    5762898114144723545264725910856590351827326154947872096672645382144,
    8168425116238683608738550224288855782153882991153748411826594381824,
    8473617004769640658127440347104268763759933792126114524197006868480,
    6267464623687257158315904318342701070178484003425682787926016,
    -33894446920520540296580871515103981459716487634029743304992310165504,
    -130694780715208403574687439121274617134168511955431079796779641733120,
    -368825490812157460278440851328280372232649780271195910221836769558528,
    -902798682836321130735468540390286464985488412108722796802875538276352,
    -2021507041473556329433407905383507672228829855107845188002587403616256,
    -4239867702903028757487009365721901396405649095273017322300501968027648,
    -8435092708447139437590835071488749346599392307651144876260299926142976,
    -16037477670339842276892276360824567015742272620764863104192635520155648,
    -29279916140487624625724499516328961280321784308099226112296123348549632,
    -51498420954316002492650329763964187572129950520488376834817584562962432,
    -87456418965250390647585014292179995220012808260534580205699262161354752,
    -143638762059887919733407129705379356622208977427862367089637696022249472,
    -228430357647464054377920823360731123315669837749341004895833240572526592,
    -352065900804034724248959584556273225195572669236420011461574804646133760,
    -526222032306709627037934037354373863409003355028613050348205982999379968,
    -763134367286605369392464598881547881499297796600357083326596375413522432,
    -1074171295366524186298435254343817017466632238060085867382627270863618048,
    -1467890361455387350174732163364763408885833522042313768924101190166249472,
    -1947736075668397404727071692777596889256831492765785201230035511368744960,
    -2509689429867753061348662200332807129826747206977466559592212645195808768,
    -3140313036097976896860396802192084596988573736310456632941184156663021568,
    -3815705898268523030347611326824937505350184924010706361596105457395564544,
    -4501845069142393295742244753296250180095907357852048278364195756374491136,
    -5156622779758428324472056052857226848619382150615402717472821702685622272,
    -5733595025469268159324533458321303566597686920890531420252051940862590976,
    -6187089480619848311000491449439286073748248814674075719759580510107467776,
    -6477960771125018618775153634226776232026396419103201838041658725043798016,
    -6579029450325291613104353067211729250506991636346330376392572807455703040,
    -6479184008375517316066527400717027489616411625152193022267111386415890432,
    -6185305337439936503001570839817602622707736575320802734477448863813730304,
    -5721568220679732090817403638834716215024295944342810188400147063440932864,
    -5126197326515365696262305948865942943828230792650550218504320012515278848,
    -4446275217038794100570126284863587487501083023238865824016151064352915456,
    -3731581702516057154417812020948343858744843938334284777221973200307486720,
    -3028590005948650800045763716483291767930744737587131276116893790736744448,
    -2375626788128105418761553747973716204466139560811844042654810848284901376,
    -1799867431750656720719489836855721666861885419515234502035652267581898752,
    -1316390159238692925876490555066239195634830512517606599446536517104697344,
    -929078546047383701408485210193700831433609372541893758686373475875028992,
    -632847829647094562348817014197353075422414815219293950502614434087698432,
    -416532445275221130120083061061701742802243485397639446466631251880050688,
    -265807947452736736253259743857316036802135113080731351450978344931164160,
    -165680500964749518222107407207945787983054755896373106621190517836218368,
    -102290350308263834168337841069759658848805721794726230773831371266719744,
    -63976118896208171671695338223655654040165815135510310892879445682552832,
    -41691921895648650252513614837985663346096995735247581127694069268480000,
    -28945374189732750339075015416606930116248552990865219622431177580740608,
    -21440782945298825905443230287416836445725153518742400873462497531658240,
    -16588684537473358778675453905531252857135481428476624265325569883766784,
    -13001583362996152545295610948784949770956194858175661483024379558232064,
    -10051744741968266771927029407615759855404900085312779277212312848564224,
    -7528634168659997004768196637229342409211253243738370571811185749917696,
    -5404306468434258632936525296379739615437135981187363601024299370020864,
    -3695227603890469234490999692350394048609905930266390185349487091777536,
    -2398056844109753650959066033340199089537311894330701901954528099434496,
    -1473634707276647235541534661005739912769517895178118710785731637280768,
    -855992710210554564119335505452164655633660701922638403937322506649600,
    -469257112265612331435067058445813007954623833825933185800536579899392,
    -242383741763884709599366388610373358497982650164481957513690613809152,
    -117751694172383645689526253887666786006514761909141848644264778530816,
    -53692783743354299152939139356598169725991629495435880511027059621888,
    -22926278111778169893864466270438546982896347843424616813189526454272,
    -9142194965065096991328339548649985172945561015354840553529345572864,
    -3394050840050008982801514618516232706860967607054875129225265807360,
    -1168905549569001565618699510549720669855155187115978575096622088192,
    -371901269126817943366147227559291569653748858947942621330880331776,
    -108782193734045119862412452168283361721388047359666584596772814848,
    -29086911381483096718110331561216702007301237852861105052625928192,
    -7061803447675858720463138398088028812751502330836881376213467136,
    -1544163803502792359351499654065525658669765934319761516570607616,
    -301122221980726440179344592216597874450214899322562999318740992,
    -51729388840831778842460508424364054204349131468644534481584128,
    -7707228184260537412667268464246852843839190739488083059671040,
    -975717403371428006673092023550164684647182185914046233968640,
    -102053362008527168323843378314143804827211569604322844999680,
    -8466815714654086511233809076668323010631530746903676321792,
    -522406811590077750651631541061355365044633511765064286208,
    -21309375542909573226320436871081847138854574512970661888,
    -431014370868531241413285101386024457892770378114138112])
private def brow12 : Pair :=
  ([0,0,0,191318652,40939758720,4602205745280,364744781857224,22791077387333064,1180398096482768424,
    51941328753912473916,1971445865582028528792,65315723017362029025084,1909303940643427058858640,
    49737271175194304278611000,1165223660410009143440950104,24753942590970139171168488912,
    480381460486350671361813832296,8571629987167566621911339270412,141437571157023383584262687457672,
    2169081410990031825947179536065328,31053870088034904637215486763901472,416650960269714280884332776643055744,
    5256960601088891788510029540916743936,62563512772044872708152322791558139904,
    704213521357888579412478090556964081664,7515068789658277070406793307588184493056,
    76199024835958456887689904861936477726720,735538577676839383015917874808571366346752,
    6771343618111680075948822675489820619169792,59547566247671883952481973925929266740838400,
    500980458908014533668088945601106853208817664,4037771115419506893938513565301156151352164352,
    31216052589141831228741906033133459234604580864,231761113571705095664871875631234679695227486208,
    1654261718199198181402509845507223895132369059840,11363471795371528399859749439156081536970511089664,
    75192308029713793347136882836220812989669912346624,479707548666267827979329899579162555161689299353600,
    2953116846109834371083779861149397002111496960868352,17555883939516332504679193054201242163777034552082432,
    100859853250099350640795019054991160465316312254513152,
    560354762436338502474304145005303826772466170253541376,
    3012546188146113702999020763467939506648869815803969536,
    15681568044091438570847314625779602847992988004675223552,
    79081158736522027202961309955518602978241008025194201088,
    386554997707813793911554818454328020971083848446342332416,
    1832383547093071777798832767396444719481695335207279788032,
    8427256524022534696277279674654291145900695170239113986048,
    37618816772245606594884778767897755471134998042129073176576,
    163058870930735205151604218386328957701327889076157300080640,
    686535150988372016348991673859258183488798236935466547937280,
    2808707712080945569687518724514726275841429025239348451213312,
    11168891089763773749827759937794646587981063985278028676595712,
    43181300180736190215437491738463542814598368046442350976696320,
    162358135288747468110344734589280429598306918335032749769883648,
    593804724466479262727503335586983094954626539295867778319253504,
    2112958140141828407285254270649893480694357708823417063506706432,
    7316268575798984576452963276609364683701847001366693531395031040,
    24654752152698808746458060552990889142867922527313056598864166912,
    80866897345921409330146832196438625239094923919866261542296092672,
    258185609027702345349428266821430978353473905320827031617689092096,
    802416917922052210805244989015787983787737558310345771275255808000,
    2427574122191571554688476686371188927269158960172468586402889596928,
    7148689170114047933913229172405116868597564320009323852010698571776,
    20488745146021479184752721917262335855162564557307193560937279782912,
    57143285283063353993579242287444637882048136996746339211193561907200,
    155048899997395714322022821693999586444116317546791117412364860784640,
    409145785766453617955566820917002518987783196858022796609548267290624,
    1049530675918080631062022141113158438664902296267969612175289209585664,
    2615514337141479256039262544638958715495772984435366331785464164384768,
    6327276922472237563880169252410528289544713199526794137871951004172288,
    14842729483462853564883111682874667529552853781012354175097170405883904,
    33715546837623574188519369018759743692226312183066061707343663162458112,
    74015593284445983450861866204455532371023945040356593008499707443412992,
    156607885054489417356795505862714368812550793069353193599263533715947520,
    318122880601861647241681185962395150961126025237307268658700908836683776,
    616710492017872791380729138040874624559091519813211247179703448615518208,
    1130053560875254944842178925518557191380253760439417789976748836849188864,
    1924297322305582116242039753088615026641302440325919121339931500451201024,
    2941891474075234433845091192699787678316405606265404855869300008527331328,
    3693487461825938379444871412031767826135472875265343706705293804455329792,
    2518592473557904338034063249368299600130580464163777165471875366893125632,
    -5037183363930563532427494330386902398608814431584043386813497625848840192,
    -29547897753345388834211353526353743975353567621130172848624713351175340032,
    -94140527240864864058483450696950423433331125324446182242676238735816785920,
    -246310065281651750388571366094172962513171607890936036033247205695279857664,
    -578587449044907033068069814886800793868514979914304662798674067716365615104,
    -1263023140191342486649370751374201376269130372093791313876679949725628104704,
    -2606062707487575817973608093958822271730708435117236910178467724545776156672,
    -5131727200047430844235699441898520346282231590744172207808382380219979268096,
    -9701371649794987276642805842158897189223947785627926370737555951950602698752,
    -17676655909679269456125392786470094537820390921001652181475379616915621150720,
    -31127458245202712846303369983741154754497858610219194661774992773225534980096,
    -53077043333427727438813951457701597083907051588406720498207485111860927135744,
    -87762095676867995073441993092903514410467066785297825879351597225849019957248,
    -140865624119481352850170610906940189619503542883980787817298735481602200043520,
    -219658483050474139602090523856055358900815236312666650578994424384254176657408,
    -332965009856499751628708821305057674299764363206112235491544897924986304462848,
    -490857144239922011404509711844495746378650151002165876123317822877494985883648,
    -703988006894818535081894150834456485742555834469675946386374950456402083053568,
    -982508423644100313179686554864646760405882892898743582914935648500981461680128,
    -1334572930295012304392657550295155016745857087021272921588283525115340153421824,
    -1764533103892754283019245079279979795844610225510790167008479791562736254582784,
    -2271023746672278852726366997229302484309798513455787900139451237496329410183168,
    -2845249437075281581332525477108051585662786525329862774001988997663487292342272,
    -3469845805264843171805145513178306885463664398418385940658601159491279359311872,
    -4118691277608777935357347448728279853575972616759328649915706936597022089674752,
    -4757959144620776276030639583293985859738723345155054168229244417675308717572096,
    -5348523050537693366579671009643865655306397752807577345873399700865086872616960,
    -5849582698302496322900866229273695379042766197456504064522134652298851438821376,
    -6223107145377018324033477992924209955706225743194142054378248327923055032532992,
    -6438463918267656318091442906482431730425013724790505241961284888116867350134784,
    -6476477908830335235225608854709496911958042537022549370007135810967950568980480,
    -6332191110175197175160642494677578090418466689951595876167861263697805993574400,
    -6015784197232586426224601224324988508033835809768424769686899203905692918349824,
    -5551442284604760907818285092880091072722499264273961842400739026473711306801152,
    -4974330387434708161584452867336787829805613339206513673317659388070656634519552,
    -4326199191415563636022742543639062157102860298771851266551086572091844327374848,
    -3650383534081746882289739000111300102331425967323877751853757631887461540954112,
    -2987028918727590657839461057377456173671823524278697422271778070642771961577472,
    -2369275253413292277444164149277172885928194006823000110246887919614861682671616,
    -1820878585748199246058928946924262679409916216055652979767672574410374730743808,
    -1355431511028582990650098991301683662358848526885735485152081876435289132498944,
    -977033031448467003511805701954513647692513212075804725855147088407065725501440,
    -682028012191359474684210662285989116080176312673079543771900907997196485394432,
    -461323883722398770012057707558219861871680925591565470383305746576436017233920,
    -302800613894365030236965619710792448551061106663244257145798721466740699561984,
    -193431626839369934384369868566406111796289460566411056178260876560631408361472,
    -120884021863291256824982587009203403217911519725958235004662453825801325379584,
    -74520849489619525799194265438897790862846911702105504938748242319647805800448,
    -45852215240675937502352568900359581915303319620190526259268712350556327247872,
    -28558480671420762318227300025519279279571207240365709751314215935652321558528,
    -18237028359457501769840224809791470067040876964945426997005191513272009883648,
    -12014480448970366735617339274138092125663431761700952477471011388122409730048,
    -8134277729243033193433181253236150543604802586513184589559141385998998437888,
    -5589852365385091411710099940953023811962868452189945612598721147717243895808,
    -3837053782370636838326445926654221449347837078690485851698908676857962430464,
    -2591908055179503794609980382314635287690223240985217537401981877965421543424,
    -1702849257151766400060828249438368761338632382917895225996118566195771211776,
    -1079043104646060675989140711349474859815373391697205415043694796961073856512,
    -655713589252857266756626077711846149090914200741675081188938803454559649792,
    -380601944401782327659880939408508564315303503454937245379827190195539673088,
    -210397817102581514019498560278928644917054429964981813291016537169777917952,
    -110513006197131066211151210794483002397421107859501411278542777928724250624,
    -55042464420951525257771293774791055208931369002807743503026062430117560320,
    -25944224131105515428036692139817662110387494936211085460179006999242997760,
    -11549608768106149762878836721320775731897236244100703140823202522166460416,
    -4845554682018179512296844066530378195408306967403933388974784457406939136,
    -1911374364243375657642517743786107977752216616578064621031335057183211520,
    -707024916776000955222209652981592460639396384289984193669151022775271424,
    -244528303821605159454283880021650143403031410507054435511820225072857088,
    -78809195826816394720286976728151258643319584436805817952257499505623040,
    -23578755487498321099194462959855433141085971928734944576136317327376384,
    -6520138940595691960803902677212549006408911649511810601348800287080448,
    -1657982491015726568575656203059905059338346421179665214320335579512832,
    -385402688124172456389786404055468564776697044123426454561695566135296,
    -81324531749289091923727930564801977164438667949526824808239822012416,
    -15447819795599931550568033163145387187404033085538719893369877692416,
    -2614814060965325235933506726766030620558815148980181073322630447104,
    -389477877049266854495934605982094142280218320769882424651313840128,
    -50242081714563309239711599624961459984555504649786009714746720256,
    -5497035899307802706921578282699350948472166967728059452229681152,
    -495778620095065075868171694829395503733017723604300068403806208,
    -35369965904846058031585568599373286410673956563317844648919040,
    -1870299145934876946861678861162252624169914855477260027166720,
    -65114022674856691970720477156251651051721716863135809273856,
    -1118450723968472223964441638504346796518514563063260119040],
   [0,18,409356,2009940444,411583029876,44418980606832,3350936798484948,197915637780296262,9674412309814771872,
    403167139764577588134,14581006946896137540012,463427384359575373773336,13076896360508375451808932,
    330568313735403232523603316,7547077720074576876242659308,156765828304697438149627559670,
    2982331188669148493736972235464,52271914183252441882466826418020,848566095781999818879509087088936,
    12818873690465379450562869666075216,180956922436857108291722816761488096,
    2395930077828656902529399673431609472,29852596930307946174614459631807039744,
    351059033647817605286140969600729431552,3906745169627821039065741741500044873728,
    41239878766265548166086830226262237623296,413824919629492231630428671408639882299392,
    3955076926134714802264837161633279227744256,36066020420814675003946063224561281333501952,
    314301208050941302334662774534037025531445248,2621438990801685985055280358393533973532147712,
    20954119518205830780058873482890713649414995968,160723621395479820124676158169321835335500038144,
    1184335772803773661662109214225816380306864472064,8393107307029299238115693877782794319351187505152,
    57260973462758536068474394132024539062380060999680,376433492324801984145783051347491795115449019006976,
    2386656111149187177489777904430266925892616700559360,14605524192539472555636447178006732217978298499596288,
    86337790272893171182420781229396597368719793014702080,493345042578983446394947941977333867328498336949862400,
    2726820456034214576963666447147900945326780172111708160,
    14587797728864534030000851489166748532780390045943070720,
    75579596448632522790424986539668737641324755497712091136,
    379436450005702406365614336703219552540335644776819851264,
    1846782828494718987695390323079807213807398519526979010560,
    8718524723320210877573382999993397050927716233644903235584,
    39940619234015454851348899829790711015030775142580750385152,
    177628286087499568120310537734429436199994064569720192892928,
    767190341414968710434824016777505089657740173502182863142912,
    3219167192204806418768354955674022275787147581881486776729600,
    13127348088461471208984851796007503694120544288970269672865792,
    52039765580868685173010639607605737596794353452860250951516160,
    200603539646600188434141289058080325052361014045831796484997120,
    752133854827886777595347856417987281528971128143246313727721472,
    2743478202444049955742102128397343210643137432023153249311784960,
    9737382475459471686864094064092544977241947551760591387059290112,
    33634840388032838807285891587163724073734729328556809858716794880,
    113084230731230404599140844450669694283105275067790795520509739008,
    370105558124158465810406833271294846902345540974629261725698883584,
    1179208462534988566568471652443591435627059638658920431256355209216,
    3657727370718246182949281335998017486018123978269624954267876982784,
    11045469384452133979051112677948626234926958920593865270429422190592,
    32470207950853333969048386028484556440618211845665067758196820541440,
    92910857734060570846998531467981676874782847879272143779269546344448,
    258733840140185724790943981521375867343939038986055928711245102841856,
    701030917389196350442846794537988602719227190046415073258435455746048,
    1847437212751421478091434872024232132650391879450914629540098663776256,
    4733166003117888082551165488028516052849336369058964048585277424271360,
    11782022250109273090697969035306778569950066619753102878389926084214784,
    28472537795460607965814326803517517701770112192661030183905851640643584,
    66728224157464878015324664205338479412428596364219125840909421105905664,
    151443893060349806500265930663756793688831744973290477371344753547804672,
    332207436444328538689997792868029685952971263895561345552914631717027840,
    702429398963986451808073161322521533409471267484145352089050918328205312,
    1426017526760121777069430069624686289040762078203231462315610810584399872,
    2763056898923148956274460477910033123093171590189030674333438686093377536,
    5060849212134732587699056633562966830523934473184365203849731327758696448,
    8614885875254226291291669104099674994957458885460963560381288133550931968,
    13167214132833105794691400622731266841594275377115640281621801626700349440,
    16528389790655107945357480899073696784696671765695556903446215069848829952,
    11269771833898080451250824659758845842850962452713659902109714409530064896,
    -22539544537489791311462896038830870926706589617130888563791376425307602944,
    -132227120010152442803868444686516513563788841033878022658085234546340528128,
    -421350855191289160678877546958822042797927885212891614987642604558403764224,
    -1102705395880637569226812283489768816452827394624803016019479561216249036800,
    -2591154797486233994276428840504425929068523360463529153771642966789846990848,
    -5658740513346793287292511109261519887216364116207381319482257903548578660352,
    -11681935514224168025798698648463749597932402056483370105636156901913083772928,
    -23017206371472036916254273550148354390107403381903896199253765141390434500608,
    -43543092755215713566700500661115475674400437177142297165305507315680207175680,
    -79400215261118725483851303088952618013772182100813838440975118018314103685120,
    -139939228262121216941373303490409220095351288793932114049017825941399655153664,
    -238844958744611325420053698579839942576447102283188422798229999774020822630400,
    -395339067555261723791052686310193124184456846378542010068076359549584542793728,
    -635274795930084201292093561459094230824367683303656467658314067351269892161536,
    -991835318445460740207088554639999468074569064525139063621437922990895902228480,
    -1505452456769078827474631501146230458659892954609284328551149720861536384188416,
    -2222506785387142772195738651075138581335818105264822275894984612813167623405568,
    -3192392752051150506910412623618404306995156217619155679426451762565131507073024,
    -4462671300313556567831423495479759403687163599855651580780566595284619497570304,
    -6072310751816508004237926765705722576051064124944955876571199461928495508094976,
    -8043427083397140756420622808300772411296891043565809616403426216033059004743680,
    -10372426716588270049449885263882696552408589496279888574048165026519721718054912,
    -13021931213105183577303491625083836956215106283168560056761820105735885681590272,
    -15915190964854336909824493051284732075039552736489191733056838536163195990573056,
    -18934734011181628162510538810732932600693644233659262608807016356730449573183488,
    -21926641088043854507048090530898275414454316177097317763669766906967642460913664,
    -24711063008097709907146296553119549699101869672127066015261625293850814860754944,
    -27098487544963706630521563970935716772716016331421081823774710116701199581315072,
    -28910022469778984989777448848835167416160738616382589065874422472290945579614208,
    -29998874438799720569617146013110638272413350556224340608987266052705228377030656,
    -30269569322539326282596862389133947388148322183516512988664608673244991270682624,
    -29691503984047810538726422894755611517652357253198718510732869693152777300082688,
    -28304215169453286143597059644791832215399988474697076928685736853518996415184896,
    -26213175897448492191034586198040979544505815073431470398559165670148170997301248,
    -23576681932154035114784242204273219059823414115212144218109499751420644560994304,
    -20586063688904023991628118452837102565882812356684152129970213303532645865488384,
    -17442652628594307136325421942706600166710549034438006514473230992286184732884992,
    -14335368736079871549383381515810675429634585167815954481950783179561171159089152,
    -11422401623095451549569615151915307196526447048633052214888914864778179589963776,
    -8819374652035547472592599216238171804327554318122686173643622908989932820234240,
    -6594918608487789422974608960812048941167315044816028520925508850911627920277504,
    -4773116205452442303977349627637269878479294794343003746442640159537271089922048,
    -3341145134540822991833378341066040231979154559942761602247563093440025650528256,
    -2259849732421750693861727741972526583411195785368210353695597037214224877617152,
    -1474947284469489033171817134234348625227199463402986789834914876322998644637696,
    -927013587989569123846972438152402873004693705645616982008223622876838152372224,
    -559092277472551250484960566488355479384720952930919379882090896180589312868352,
    -321514733553937308667732431787195348704564938722710283606473000333709538230272,
    -174127851495073400414192966681932619493528947556076010590816456870949321441280,
    -86510228446496192382020189495927854842081518761389516205207710426482023071744,
    -36900314506423871856408008035552398017700940753197552237954327771095639261184,
    -10511054565177829078040011883444787592692532692437685207701476319444261142528,
    2257439474429460762287320190621434224360377334302690534352596496106112679936,
    7394743039122170683334202791990353857956833135937866376680717326964475559936,
    8511501848549678636823421034177354452544256500796682995554222696400150331392,
    7715952489735733025470031834743077387861472404342248390455326989541552685056,
    6194554909169615491895213165888409293300370747269275444888673429039697887232,
    4577692804434033218533321713865450101244304290914719257063913503179726127104,
    3164473904795342067064470747796495596921258370158581159182398100482771910656,
    2061392887241392858007050200294782990048340362910448937955941544456238399488,
    1269568721804622009970651470158259318209301991203484587136550167759200190464,
    740156940423573261503977945968812351666802043329479747377466365943167844352,
    408508255615287019476515229322836313556182179652924606918144426805211168768,
    213314488823056283714760200391414550753370027513709311377308448919604166656,
    105270927946565427765110229573374254219708960355075217739883647594515136512,
    49026568946173862312011060149658232360276446537731714944377622831623569408,
    21508805453209516051162686453670666934911989733366950891086630935804772352,
    8870625466461715550542756209767286388386767321275396381113099884464963584,
    3430798615654414109165658622939951556770238333671355019664185393099571200,
    1240890395175206133310456464670263937734398894527279596514502501329797120,
    418394419650358075826086803355103095414321014331010149899725738348642304,
    131027726242078711664796129599457173296603262618578598953141296206708736,
    37951651824215739493352266689414919560835686673494367452170131429392384,
    10117123775675227253447821592205749105532512475028332479789962704715776,
    2468006585734599031552071077877830947692953163555790983110745384812544,
    547198959095549000970058907451618363345652805798743260618825186410496,
    109374391148086876598974937490446584611106043137315875727081438445568,
    19514247298533297064960681798498951028566109609188862681904014426112,
    3069811818771982719264179242620845124148493881839041448517828608000,
    419182920676783876292404884588843054383083225865007124616061124608,
    48675988785323729231201695253378935760497073976900029274434568192,
    4673565697667988046345184173131468094880892371727332229223809024,
    356211806492140355608619726631283184888332959625487817960849408,
    20206651678529919939028669029767238652080417392378218983456768,
    758364966516293928432512107860266900269733372549580862783488,
    14123478904620031718630526202217249436230299750044077654016])
private def brow13 : Pair :=
  ([0,0,0,573956172,132579009900,16495917830712,1481031925374240,106103531509607736,6301094781738081672,
    315812238699029734116,13539870467260322288292,503007714377940264988932,16396088519109638205747036,
    474424168006458870631195392,12314088527000048929756047816,289368665216892649647114516720,
    6205827200354625663007823249712,122310286399456725403875945765060,2228680469318074042467858262668468,
    37740637243928734450778858392775880,596629330857119703062015061743295936,
    8839765401903771498653980957942554720,123172706669208966499789010985818341248,
    1619000347026795423540288776519221256832,20128528988354946840328802374302330355968,
    237279426613628556322582598478951730225152,2657890426756248261879657837650252293625856,
    28346561249247811367194983919195963684663296,288357684198710695431022007098201268029218816,
    2802505804757699211840580740904296851682656256,26061791385435502874813088644360873176312135680,
    232227389938907078671917375168582029185678344192,1985354956418036107257980815660747994596931665920,
    16304319333307523111906241615306697860928372604928,128764240116064640324914847315733034799589917982720,
    978975138547092595928637250348790472327564281511936,7172289889151748571734135298529777644331798715432960,
    50681857405739552239658001657395708214406594405859328,345723896783886206341419302413619032137520780595429376,
    2278447324257931208907334520428130218245703941224398848,
    14518120405194152022311775430491990356039284121262882816,
    89506131635689999302290839583505228868016767433699229696,
    534265120588285868910800247055380604879300495845409947648,
    3089554381346688196211715860500548703928732329765182111744,
    17319167434693683872447170333387974042076556203531570249728,
    94165603962921347680796766521625508178678894470588035760128,
    496843249316694606734942498891755803086615926205310509776896,
    2545203601750689599214848932408439741534389892348331555815424,
    12664941683038961701825302050076691810919343377117575775256576,
    61242201784881793798005462830093746117996590739578431213666304,
    287901042011717192644553846723489571679359109909164487386071040,
    1316277398980705033169244566301529671191999543213652017380589568,
    5854903166039290967029510027931762794753312683735353902592163840,
    25345817385656976193682375250025079402627690201079861335474307072,
    106817771673205297607627522176290158048835131482721979564797460480,
    438387428449972577769760499484962342425273577403514747266451636224,
    1752537685446334807240610007504935946676442573205478439275903057920,
    6826205944665157539362112513743492495174836928877377351030598008832,
    25911525409747082792178495689101319847248967171341778066769170137088,
    95873311522245308682140589128588857705853187796447448487720388657152,
    345838917575424179759495567680550653742108496551967270473878531473408,
    1216443865748407384864303254576888611898500985415241611512922823983104,
    4172661858674298574565277264027473039571998001914820387614846368088064,
    13960075579271186937350362905037955799068235373004125847461146610630656,
    45557037778441613706584297069975738016894536321621073412165128236826624,
    145025488488399152824515869710035938302606995942688172624040973735821312,
    450370265890890590562163944224722648448776170760257341312454900106395648,
    1364372637876835362069615323093079717772901478952372463930766527117131776,
    4031995017349435151544958234829115352641208768749406219362938526288052224,
    11622476131681816997640627469867118353870055699097233221594844696879824896,
    32675065023354374367214969093396369640957042444126511105748275321976651776,
    89577020446704731185035611406119871122730031290176465116707954438199836672,
    239405086424295767165257119398166820637498051285283225218790220848470949888,
    623570616141254377742536093716451296898561161096258369490166892929526792192,
    1582225365749300205985865724723295227778090573760711675066196077234406555648,
    3908773922423748562026954671872147047634434859670516323210011204574720819200,
    9394827900241572216906652429009437067194388076528537707812963095542272884736,
    21948417953780803011236291724585899848232063898578933602081316154262526361600,
    49778496048314079669067810484627663147154708181384936518659192735110042484736,
    109414832210459921860248923492940512227582007305414986597956226035062941941760,
    232544155589716267717273684333152200313619060535886326993969236319121419796480,
    476333384336442838305592433497211120628900365468635217311493691685607697285120,
    935837297834457209496794476285778846662837811174494651140638836114861955481600,
    1750303986133950998724551004287724759892560430857966599415869986993730217836544,
    3077320289888330106529575401033448889024287236160338713116952454284604709273600,
    4966970587302916278337093051302606738339495848773751280219182046166885255348224,
    6978415974670478907205101170251313079180031640128459205193213912634005808742400,
    7200949613065333934775266184730093156264614808952663246284365087773136248635392,
    -393195425670417985629580376839317505936234575039619145738487043926786048,
    -28803799834602538881218393109501071076011026000076469859207138260890527715033088,
    -111654657318883330022454116834472420797589207171777920703796582624261780241645568,
    -317886118189646300312022256856041364682306563848935530482856279853394964917518336,
    -787793989686206561817217322924385946645561852437063741422009424732593616442097664,
    -1792311264122494846162595568879934758281082850286807709731997501664787649729134592,
    -3833189529018415929317066373462260970043461857771193360146728395052458968113741824,
    -7804246089860287193505134032422665078247164669602279237685344243762743012854071296,
    -15240013672353296249496313721312642054343697033554452713680732010629137873699340288,
    -28682441697850937610852858213418458120421183592117440503948521694239272362162782208,
    -52196536396384576624074422763109578342390401334143182196946345195734109006103314432,
    -92058337877408999634367868917197289812608671910976302610221442954506021379671851008,
    -157619058652112385610162317521773405275642605482192393899616120482571401435895824384,
    -262313380720534609928879831083530368133895071785717994903340403911715519987309346816,
    -424725391970843912096148638849591572611656215785453472395164615186089613227544543232,
    -669553854493272654585540576269078188690665406331143497807227488004064125990530449408,
    -1028237014444465459590404414100602186656130875445476870154040606105706164818125258752,
    -1538921475162887210372108332120895195551457354745670216586335109054348142868495859712,
    -2245413323582374807813763289415068474767319598833070079351730779712289483841133871104,
    -3194761825392456786071309230809630092169223071157740822376405907476156274837695758336,
    -4433225283400270236686068593705066746219966022088121721644548125781797719257198362624,
    -6000574211139668185969916481240212331484329418740360311786725840708884065646695940096,
    -7922997525987434616391470560568539932472255677738190680841271014125237038813429104640,
    -10205261846931207995762867375864158979611506599442233571081022516023217033284138565632,
    -12823167081731965866360272865514216237740266893436292715481673435814579479992126668800,
    -15717649514569078734984558079548006896285101202176224258720528418579511042395342897152,
    -18792000809614976846622787319077932615345884886125400942513270585262079412110245232640,
    -21913506952317723537109748112959263858388628723528304783001655281511993541925095342080,
    -24920320957225032209386128928989761910299324159475639465794951484288831538095005368320,
    -27633596596304724559856951656351560289736646809922582288211084037188748323112091648000,
    -29873942357276942639756774771677627024400790175267374054183217886432007623842776219648,
    -31480294129314165119411292906359309760000188205286114678810970105831026562378665820160,
    -32328577186143781759985244064559251584369754022586020416686004190660932172542271029248,
    -32347238592542944541598624489440202499269467166599472151810665706304958765275598028800,
    -31527005260930470806896024248527367400000831065101128815479977737534618910901806301184,
    -29923058718711617289083487420121808754816057988280659792356794430985514601923274080256,
    -27649072181354495018917549934184467942722874897444152588270708707485281141296803610624,
    -24863970702520102532850479312682799850694378493120912608812588054605570324080598450176,
    -21753540364980994345380392610159901421379199289192967742669121759573522514882475327488,
    -18509846123837482141255259053851260383731080853599045784258504819519625106941896818688,
    -15311643543101489021932449712298504952814020655930726332670500558013815890716208922624,
    -12308562289001796493049382530429220981143726848086481021460044165142376472948273840128,
    -9610927528242233497426367784318543913478711651226843899190161344517097899933822877696,
    -7285909764612944634159530815668428993887401015473124802075840419415292874247347634176,
    -5359535113760891062404985368975446925620209253495802271220584413912122816097826111488,
    -3823191196419518200145713169862326919873790554711442125816993919925020220653320536064,
    -2642778298671092864804904836945540838580527874012801022783878930431077721466856275968,
    -1768610920709215350068545811703133915970287533998508095161934224321085159010623029248,
    -1144493279441523757266648402511018445822098480497361490457309216130213789844788740096,
    -714927728336585232107211369285341754032429976377012966967779841398866933628119547904,
    -430004246073538862321666996016471112531351178363592869834006900622092965785995575296,
    -248026589633981115319491460383480045935917400567483097802160314812385361311976914944,
    -136275418850201719765410634955053646320362417976285342626331246812731845123453747200,
    -70469665479015780473487244035656928429967510233744323683631079810332935535846227968,
    -33491471083971003118096417783826679767899655595223525344703898233436793318974423040,
    -13840460255359903956888983379336236397050844669281243628013552052153664699591819264,
    -4137970366700731608818527464099678714919322297072789641279176722183488107750359040,
    141958855660793067306441668377209298161958964560097354487261800368200814317010944,
    1652074489163298840605333949034811140763794314660478299232956274734269821259612160,
    1873178666427902497342553324516844065884360129105885851575163637185664421002739712,
    1585653971902239464315643652521238509099749850445769909328818551215090497809809408,
    1169968736347400740892563538792460749849326350391240378704210107484757553087250432,
    789489200983240098836013142999400758631336226284331441347397235145752487424688128,
    497109534982397540305126998296461173040448952189373932065299807833363072442957824,
    294854202474567202794380867568390711610914133222147925878276076895237516017270784,
    165501132253217547225322448020721271497488225715965140301470572587678626352201728,
    88088039147673756394150025124309977200944420342027848832079875799305949349412864,
    44484901404917750809947124547022248929664863835900213199895376616375088740040704,
    21308943391642432960258208166072711138051736711291175932978888703560557199884288,
    9673500407063477996091777560790119919840995719434229595240743520408634069614592,
    4156328553251815893073134947656923583311870767095655715337624185389015944396800,
    1687407984560219269580971326536279311893796903051040967731455454511025600069632,
    646034408541938014862629916144856399246125367717884076713926056148722927009792,
    232713234026898813304967400025828250728678054320640938704270693262015640633344,
    78664123512727923109806135736916660714952718111257299078632916579707357495296,
    24878478714279875304473009692639734054743060851445546478033563451564050350080,
    7336399263927612546024167459452370316151013747639822500895458599626285776896,
    2009390874695986048220767095855867894573799305842253370220541355927132962816,
    508896152973380746216381126149324806442332939349702928840488194996271316992,
    118559643226622912155403650874254359577985299312703791661873652505969164288,
    25256694071548080354242605296410537858283192082203842800343720493318144000,
    4885079190149629083881281153485757468734592544107739577081926822299435008,
    850646608634239422235002204263065100799622665384194898275813687807705088,
    131993580914707934516507513498073152517367844072142790655326737301241856,
    18020562251430283317232636033534484914401470822591945661238935640080384,
    2130117672863758342029646866037631557594272443631253656266146207236096,
    213456752093133265672949291738588609751665028805517062638120367816704,
    17620074489465646172572868015986623952281955509881162954680030986240,
    1149363817477102823688937768331130653339218658987906587434248306688,
    55492241275396013800192803749906032978226745956449108527729868800,
    1760608378807006761517532016763528924774135794415580444054519808,
    27487044992249173376150117707882826871239013901842680685527040],
   [0,18,815166,6338717892,1405478524356,166752942500592,14086246748407128,943435313296742394,
    52515467981804083302,2486588177911037927814,101635115942363554139922,3629221775905200918440832,
    114461714128374255415308192,3220873370346176314230275172,81611860431724305631115787252,
    1877516508299313352778027498538,39503910350780759571295257431766,765093848948324473491783351403092,
    13716890126134774148351978091209988,228774634915930925072989177305304632,
    3564950000557966073842548658364483904,52101308813270161317835112068503093408,
    716566844584755317900801464170324128640,9302003376336712163188189971174035601792,
    114279088947361417189480972861517569424640,1331885666250834233961812239309498331277312,
    14757553694370900460488445870089156231929856,155761027275399376085780981049813480362127360,
    1568824633478312470302329035893913558470107136,15103225244326912793795053333958786477256867840,
    139186103166196958504971593532878965822982242304,1229571011765944724627272656755620012627894173696,
    10425546999961327008792245909488533257123007823872,84946906540408388844700675087461033656388252991488,
    665855319429800983651204199711112162458217429860352,5026242562546448449945365738391563690144918516793344,
    36572654664554075110365709304301605873443314135465984,256749906853048373208083743985995426012629579482529792,
    1740489798380843645948639456017563648643882712423202816,
    11402075773709691098541991652723244366754057525816983552,
    72238792743478845926766425370316635303582252896675168256,
    442929420604439873245322943703503261572332099039446171648,
    2630033742567984756107993286713148901110718680289687633920,
    15132796703695681581530259453060636085327415863792185114624,
    84422981069770392859587177393206180541232872694457240125440,
    456902422332132632905636433639140738900117719942239744950272,
    2400110569509458969376831002216668294913200545270899436158976,
    12243190205577677025322072858599805351159499598695752557133824,
    60675250602084481703094234362864195488433620572456689269211136,
    292259362170942746429480188967827872774032898632604106195206144,
    1368800357305156206897691691279899981371844637428180031838879744,
    6235779823104824874061588793747983576807704496603434199982014464,
    27642302417761882926063283509868610027254384316530852154119815168,
    119270826048238824828636081701435717828155733616856032494456143872,
    501077504623974722541396335849762565576682045086062876609539473408,
    2050269207374820531124417639244762531674712517526368759819477712896,
    8172737312540283489924193054675553885920552181154263688352106545152,
    31745418945062852531396708384824671991314075504365060727631647866880,
    120184524466299877978136091332835499913559288812399499316748749897728,
    443565696695914391114762579985724140877651098563118349508879560212480,
    1596202457453919644695305332771265228697828281373336761278016497123328,
    5601545490508331678790591678352863439517054649804898204722400572997632,
    19172427909016802282492018288105324288161030778133707012805373382885376,
    64009582243350324208882645784595014670918133870502321792931456431947776,
    208473081583832759802949111801667140665253835634390307779582573680787456,
    662397974266401412445909976086476409995398589355325530773107952853188608,
    2053365847584598864999308524249797048067171857882234122592397437333143552,
    6210011770867278857695592034718510379828280605063740870018320976305979392,
    18322389790653972129732121919041870122974720951026324415314273896857862144,
    52735437522362409022329905112427098254327505252749782871403047293437345792,
    148047253824930898192371336692163408687125410104318817782890245782050439168,
    405319976422881535824187096854990618865694113897279119785311522617758318592,
    1081904850324327466478528967384721529657388003813091902925701884594909872128,
    2814697874600915950432537230728548956103501219936979088461547446432906084352,
    7134121215420192640898446058138172254115868829366137480820004818757057773568,
    17606526654176112591855891723058365324290516952351718339241555931186434408448,
    42278293321669497440922356362409753986990708840914529971656938552435446644736,
    98687317547776023455297346893720245129049930827230107743290300974299015544832,
    223646958308203801691584808086267686060693851759934747259979107505959071645696,
    491240019890864306245904538884111899327494521231581398820991995309782667886592,
    1043403186658161148967918834546478858399927234381137572083844770902562469576704,
    2136089793010506594529566527154026321935919668131461756823541193869070922940416,
    4194719146051513703085224081658051244390477425969699228288104317107272807350272,
    7842276380045366531547993007083852745997522373421456203219963713541345330069504,
    13783495286768418161059294561459530066717895263719061239620330978300601409994752,
    22241699488707674665020135978380290346968026719178930869265533392508764179922944,
    31243130991511964310363918312758414546679330625740588304349378074011680781631488,
    32235936815910208130681758778180880834967869552450388636680710014143388704571392,
    -538910845392420395175272454479929235234583993899267731671228869769166848,
    -128943749152550658777972983600301500783152533450402733728481035875541960452210688,
    -499890098196751241168879568882444288462621782872419884443487608198546006367797248,
    -1423468768058370052597951465839722716943018092022726763019628822362964896493076480,
    -3528574787385405598701142095871272288961477576465796317967732561773712546381955072,
    -8030490990271545547956745574042610062033966324240364877465839650865129151310856192,
    -17181569568321663636068393129978989526796192609822397518007586294383674101776515072,
    -34997695072902881666642517301412258476733151286723086606770871251281359972461445120,
    -68380471115744978391764865205062863459666207076375390627148653286579014098887901184,
    -128775623693166054137464153329706301610273541054040761649254931404568881737322463232,
    -234510833099596179219349989274878943184230557388536238901649473003412078315838636032,
    -413924611426291442093208426478565996946445508597064180770881673404449424070884196352,
    -709312060779467969934943279958393090632087748139334062163201268027306883683929030656,
    -1181554005462471006749152086308434633040445677935015314596922506893298761208980045824,
    -1915051084867490276047983592772519694172684492217280443398693919758071511041875902464,
    -3022258831582305920826264254099012256021671792701696352193912968805161320691194134528,
    -4646745945598544049693621996650427255275249072305876382296422415059161028826742390784,
    -6963344157767272166633406328740246177619050623045510179007507722469521076708846862336,
    -10173729786386527049982795220164284835385197657702477513491390098109288481623201808384,
    -14495806652364386588633679512751630388891169490672981169379930367652032037994675306496,
    -20145680608033117186200576347369185112884120700044698408155437981813113371026180276224,
    -27311920661450209445040020440011466271968640886152671770085121078849769738487134683136,
    -36123194211768694935357382828391024018567121773429267060390387319406757436910045495296,
    -46612113985622627878228521595776762956652563354373310311964251354315110762589267689472,
    -58679956273447352119317713029136979955845045741179663138251578248346164233393064116224,
    -72068382906906368999101653872025099072103611396337581101294275419772804733643566088192,
    -86344938348052095396415329190261918635831867442919922071146535503099630147681652834304,
    -100908469597693404401128611132095408116505511911287799336916637133345160566927228141568,
    -115018501871153189306424416997245090763015421401280822296440947832740736458305445036032,
    -127849096459574455642438522338333134706542748201404363612088721233529826503484541763584,
    -138563308832857400887178041341165865613411302748920567063846717196228352994231418093568,
    -146399893634871426363046702859812169745358352391927174526765141964508292154494732468224,
    -150760396945127924151668182986392936945214957796772203002417686711902090871840301907968,
    -151283200885883698768140858217262461460934614987573712215711579149388453222079522668544,
    -147892064683347190514877792504132178713842197827634650110389148438332028417285648547840,
    -140810298127683657896850750343834277681232730194347962994354476851946525692433746886656,
    -130537318088112403326664290383052279897194256729035909874127194829177718944040673607680,
    -117790838008798269683285629733937332602931268443795585572379853972218492328683426021376,
    -103423908141808366596875243988795695467398399425219442553494471368321471107849940631552,
    -88330135985521986189535402775813224847244177922840096339290768623220653656084177747968,
    -73351794970012520453992978545633448969679044408762500988356852636555106943077485379584,
    -59203977176798475892929977242202673320291396322176185007775721035066966231417574391808,
    -46423978424824158192488043057878940094443910410065820392472920620932019115744431177728,
    -35349779278577871306143530557420717689827377043978937462363221707558427473047766171648,
    -26126088053172256320354529817219067669641629104227357261941482544038564600994301214720,
    -18732098382308143744117512848250021848161510400612179479372160766277602313544478490624,
    -13022630284711681445839994314017751480680969626667137104340224084361563899617523793920,
    -8773871770554952902484205608905769144557423184153501969576052793105853940399144435712,
    -5726212728430176633910039891518847712081524244572087920496789081910847353379845308416,
    -3619022695920296857465826201714323467673156020254773827936698623250968402140881485824,
    -2214922167369741541216206451454438533856222303303621134445108389492490247634572804096,
    -1313491856547303669992696827335211768541037532938985602306184169576587499410412273664,
    -756053408223076583480323179449280569343203821932363919451628330880292871733398994944,
    -424010380081295781606616087059052505178142597760745080894219762693810955153196449792,
    -233358029141961495630729258854203419230788649017084970832384241551328831192216633344,
    -127584325243502555394619852381090118960017830434620674952513617212077748189222928384,
    -70554256497492287372228711691690529087110679687902677231683047157237288238636335104,
    -40313464080579429198588763569593309772131608360876037644470760424310882469096194048,
    -24204357839086559314281921541864198430497474105946842234508070136077637899673141248,
    -15315288448396794641155644487499657623592399926153292358472324236100454799586099200,
    -10076904851492237360589381894220453601077637277923072854716517637135893940574093312,
    -6741781022189872138888431497154803600335641533515366254013125845295559780419502080,
    -4486734668815104343377089861023482007420841798345720973658071680661779517529915392,
    -2921080626365497979085886758512095711341344328024059126672358101120577101145047040,
    -1839926057936138691721164017578838041158655364216195223663507388570446688218513408,
    -1113498436179834298337691882143642703324597987648122701211405450040569114658865152,
    -644654926940092685004203395540138081478721772499474010805469386824762397701439488,
    -356014321393702328259450164813014152936951896636175710816351647873594773177630720,
    -187152268804912997938445717807636665651392973784188248659117401271812446417321984,
    -93485688510170129609559769665928720006880987178285156426343762805602454152937472,
    -44299382107289972243570457239403141514264018793926260646618702783414963305185280,
    -19879997817550498277825640377025598675203758476730652850330280284836037700616192,
    -8433540057780828466667404378345898393036680330534046591176795809366453189083136,
    -3375248616784257673657350857938120622191270201232164178692827247995955301056512,
    -1271535074633741786546732504080802997375760165786118010139600932539216770891776,
    -449757893848019182070851712167140840755178754916321392399755879884476089630720,
    -148940581516355304921934448176060016813202448499432660078980620056749330661376,
    -46027371289120471904589103022465415787384550706173487049415408305487550087168,
    -13224247173997261613832721272561134065906741263266069331942390335458315862016,
    -3517370209464317645630761424738190975824212926352759624362507583786894491648,
    -861796064198562307347404388685570459678654669212079042665432909070781644800,
    -193381599373643522259341745067300378543826987521559924276420005678786019328,
    -39471206023074493213394045355240917534569419071440526530087510878688641024,
    -7268552885971383335709011627496588235199968130825823201519507017243295744,
    -1195639235679628080819252894834508578184990368434217644683005324202868736,
    -173534029377212132084551165143224528188429988121830260563927129258983424,
    -21877636341320670524897890681432186852664972957891576925980139083268096,
    -2347074466275613549627331408874345132725947996536569695735167955501056,
    -208333965786707138695824114497458094942875623772752702656467773161472,
    -14689200466815570784632990963789654264596385680870929007905219805184,
    -771322232989330156318543764920937700469383770987785734614838935552,
    -26812719626424573672725850555302915929345829102821184169547137024,
    -462798156746589199356085082594254829526394462209444336566796288])
private def brow14 : Pair :=
  ([0,0,0,1721868732,427013713656,59107604459580,6075176832254088,502351919085196728,34186720467917479680,
    1940113286657243529876,93173454624215448700344,3846799515249595939987656,138619776351543044656542624,
    4419518617390423617195173748,126146043396149535985526456472,3256093897306320620525747149080,
    76658038331899273928004177587808,1658075762276563528994310140112684,33152337931296603483646549079336712,
    615992381891131723851300394691009772,10684568461849710871990249163815550856,
    173686828289011036564017792825749626128,2655210022443327688582395714296008573728,
    38288743286786312288492054688259365170496,522223799043853306923281453716215702035328,
    6753173471915601903818647024283454157248000,82980467962778777485754983596980290761692160,
    970790659817213341121346522605100572350912512,10832986796379442242629552229337500321705848832,
    115497041665708674299510915270472599301675933696,1178323230818914794580329371237313085808263741440,
    11519936865336176417159089455037823823296747077632,108069847686023068153291435122405447072295307182080,
    974012387817081007937002312858468728560055655071744,8443654449303840388523365646339099714475092809875456,
    70480675882164484037923343496480139397385552882302976,567049320077900437059591137301516686298097060949262336,
    4401419126825066869524187894937662700956745633397473280,
    32989089782412501427906618703936917250793392772457955328,
    238954311659550858294846387989954526608279418811428372480,
    1674040481321682890716677013456109364233193371390114267136,
    11351237060173727764484369852336249868743077502161596186624,
    74549996027308851567254094643265575495711751867078811844608,
    474529288502860535225516645696414284172229598484498623758336,
    2929254275956826035430750761404316689186556741144336788357120,
    17546174116977646785281026469051565337803822738232883458080768,
    102041705898959730116268515024812657597853655343084212112588800,
    576458854559594131802391606452356664973353366743289474542731264,
    3164953003403427185064422933380001237353254217875201637943869440,
    16895688755841269839327949000894332902937131886058737831124140032,
    87737351431694348721036474414291524557286457359391622909944397824,
    443376805146393402333678211915978167673717490783757606827656740864,
    2181278725821532889666309742430015297329163433260305623235025698816,
    10451041048455400318241873429783407574627839151726147499298488582144,
    48783116964240693100755029640948460224186627260576234717692324478976,
    221913576354977329232029838397809617085603662698647681573844405977088,
    984094751595559139440533751569789478989286500429487458647564290621440,
    4255543041040659833051906709899505939425702295180779456371775080759296,
    17949674124676666957662734301216369560701827516396299265976243134136320,
    73867347200894203288265308770143757831333962018571407190575571315720192,
    296651226778180480790364365721947789793711906806420104193583638026125312,
    1162876218243914200184613723548176131768030478596136916710263033572622336,
    4450442449727953650700506987796738520066732796803467705767802879006998528,
    16631698816019070938045990406029496254376733624096263859651213294389166080,
    60702666732195760530068015602883818323031509953297903667906366346761338880,
    216412942397140235696766993877514460902142713558434508105963034427816673280,
    753740639641367627865362718640803011631690265388702593681029423410725257216,
    2564926628571115828895196440293623739729425439582400884007190118414940110848,
    8528744957648003343119702933279264372040536353449645165129149172891575648256,
    27713199063818195956537382240640758720747806413312978849230805413429615001600,
    88004418836410656511213757000346524468998592676889832077224001572764047638528,
    273120003952132546110662790928646042528691187890521770213975428031700501790720,
    828395495348441839331415591886343009806516461080796785118741762882149069881344,
    2455550961802403327437380729005541871825848446024214876649143282189750528638976,
    7113204752648168776011732119125333710954820023303717845378794872875094795878400,
    20134891854438743221735277348139360951310542722504610149641076485307417361383424,
    55685907106732584710783711132266353846034495449284711802001273892435865127354368,
    150444504850626160192991299508430251787341054918129875999243744037195158546022400,
    396953718743349036877690456634868440096925896205209081564871816551814742337912832,
    1022591839693236711948715212589356345005234672847454857464350555500962656517357568,
    2570937591030339064780392427315575561402012405249737735206848469712620883521044480,
    6305023687015298041496031885138039759534051802778108586734849739852762074956431360,
    15073162968423689963236240128508754769674732923348918798285568805121710833742643200,
    35097678631919880813935558165452936706542736390131045474870086841633644515306766336,
    79511656270395288347967815717045915628626295761991587397065909685033129389995327488,
    174996034760965683913439276922778658153545040942030670612369161216652300368109109248,
    373433730764132414506586115941510495791165921304190880187477940080232922621056909312,
    770539647331354316337804877683351674999643290025206386391659857299946298225484365824,
    1531281092218769378146695316400914753742603554099089000050684042832249378239309414400,
    2913385374774373591045296903864258176488279313894044865494539678258890714858322395136,
    5255837324446825775589246521714011979433869448691431456521599644819505390775552704512,
    8839022261746851505237834641670238290111513014628866786011037024024617222228322287616,
    13387679459823233419319117446858111136819651036566546644181105108617908725484995215360,
    16703799395443544836452138483439595565632631109205487929308805554883107616037223268352,
    11355000390634223991057830703381649344025228554243762794422458782435500448513613889536,
    -22710001044051822478499297339347995033522312277783563078563319354265033288326718685184,
    -133630395548523917771478493214426020044797955309521307253205615180445196506241481834496,
    -428405743014884948815052676230242246174214450121535342894228460013709285257097764667392,
    -1131394849090553235010290368889797395787694459322010056061590597216811287940931765927936,
    -2690988707721417391852390107553224260530497819562651122679033069155553814730915956391936,
    -5966613241334098799493704726373564317355953401046121113976061704782839026899261300146176,
    -12544254695984172844895830188093659594530216498565368714827116663613591299120268482445312,
    -25249043148314799133727935250773086759383972847177560460921019366218378558900184132091904,
    -48946705947325355469037127845396445726886426992956494756524045543787267831328323900801024,
    -91748321083979469305669681405158087394685622131122490340818207778132960535523125970862080,
    -166748029032576622701541828050920358714607815242781622745453635362232779535501648503767040,
    -294420667888580039813089680229260275885213708284667058859783335283134352507910441373007872,
    -505771422041009454255138608508587566195558238822314916663626075920019020642088944956080128,
    -846245954398203702590471173204440530184393506953581360520541374809132531286757095130529792,
    -1380261609051556209969237411938529640115542228548578733225853852704964389396207469728890880,
    -2195999253626137489488378475761566059919249293532851776289607084104187593925767978693951488,
    -3409806478818710578556046235232282629063376066626931745531909049838108007324668757672984576,
    -5169233824767060599575773599377996258043249747554053281783484673166063393826046348193955840,
    -7653412798444455884453413005149904458538518458566549570794430896864001976411040898984443904,
    -11069273870483879086107824607075702335516931405381474965856551379544314913386254602050994176,
    -15642102700361033550423222408677011213183827958409600936932114500677502098548366713972326400,
    -21599254729230771282762296351788076910616234276407281007356162134211567738708460446353981440,
    -29146575404545017455051978335247256706902889180906824932711861738375646928834683147701452800,
    -38438223404424469554474942220330463915068377181261907007035595945839103711021350375707901952,
    -49542083386094548935426192133454592024253018323987747412940923109114878639573284960784613376,
    -62404576097201407670789661817215621028080107161144891695957010537872765183829982439083606016,
    -76820104324586440913325166307327985309818883919188571244518862741430768427441596358830587904,
    -92411219264890556510509186903464843143154958512120692581138044328199343419307617099792252928,
    -108625471740819161799064652169916105857080745575805286934905007672944329782417326953203761152,
    -124753565063205035573668715618735454865690079551587059337216964415747703452709921896968224768,
    -139970818283404096010005682428911358434344405765186680792791293245155332183057416818738069504,
    -153400347825065336633182070233627362919859984586372584063945715242936221520516448033618001920,
    -164192354843036852680756644176051077862917397009289022120376703479921895456125754325082308608,
    -171610260220412525838604385252410152861685619476914948173531962018571099416257714985610772480,
    -175112011494407697252168564892605143438117332675140283310483340873116376494248119611714174976,
    -174414393245990488377787869898209713541564098642545668517443900546815911116622444405400272896,
    -169529941000690387796031125540035936692964384780777814805724256353153724075645590257625202688,
    -160769930876995044933088322934386952952386390173877635696305919898801245615500177780154302464,
    -148712230068263211113935596518235774338101505439430604480015495597579834846106545604343627776,
    -134138506133869791172777858420173044275764788489044914664242371556628122341391679853332267008,
    -117950229316920711260233823339722880765393529121118475682822072860010983892384531347910164480,
    -101076040242041440981998089053613581004975173360232921407832129220644667640686598522134331392,
    -84383786579329380783532022347992262095977553665600516532532433847181598848307988509069672448,
    -68608807821483672430271784683814592529318958375359378182768750737092599347428931696303538176,
    -54306372826265012723408402577284623204822439166008325026904439513600975947779608371341033472,
    -41831456485590859514902468041028575820699121892287928406393117808828775700027404378540343296,
    -31344335494210122271904042180229345392811797462418990596447985131889530434835697428814888960,
    -22836723329533827845232997440380799007241852900192332735234417414271166797154832877969473536,
    -16170953553590847841799665260992487180066289808232119487574662347137015348980709779849609216,
    -11124229949466519484272789370036188662640268393305798842637346919538932985430995624863465472,
    -7430960119531952274202395254868275414312136091626324243467379637237729765010755318582345728,
    -4818168355781231584419853885661720254593914071442853770766427339130085844618162382881947648,
    -3031335038148747529166666753046092808059397073791859282444574095809736345877939985825398784,
    -1850188551550316643176524640824711329770617012338988527155020465084679763053160104661614592,
    -1095612400104007445560923787367034269394420539542480558148936053092968528657780774308675584,
    -629771264033714148678030773710862298677499172508995292891301393792971499158676741298323456,
    -351842652439925763100568038224746296823177658837856262037656379258544301801356567385210880,
    -191528503106119354281250723200497512131321250421628113290825138831944580310319379607715840,
    -102025021189505834174704254440054894557173318886804284391214394567559562491825454988656640,
    -53544920759661939744243711160702728165457706303917741440937535569334012202827544583471104,
    -27955438789374251740446149996732533357374851934969564276696169832915644055186609415389184,
    -14693741891349441239794989672453712763164044089190636498143289886069644713091010834464768,
    -7867550432331733417665271565416367374820056097753921434900279502568120604989626026819584,
    -4324171482209043143926144553021946561805472841867031713515549973347701583741197190430720,
    -2439416004515792448585227697036849442465932398135483859482353991096154820411120158769152,
    -1401037885810460827788434706185650338004053303884965409049364637028593302379102950391808,
    -808586589353873037108636023428955520733006278013727174787242755097803388643536271310848,
    -462504412389815347109117278469822007249983547447458131053900644768951573819018440605696,
    -259103169723428657850321262967472109220660455592786728459157169144735921313893637423104,
    -140890118271067517859793121163411448337420362513499647185096914564064222203232355614720,
    -73880136747347938722959901840892442855582533755634559132838360374277231238564427071488,
    -37189241219991672220835222911892984541293848026306642679320439537029144801769552871424,
    -17909640577671229076266957919854170805359337641665748885302937763313760423232143360000,
    -8229877885596410720515527345769892474914263112149927521693069517400973184893630545920,
    -3600517077269130221911315686626907728256519632388197239285743871382630664010381393920,
    -1496586544677783833710789764567572610862637821161014002783777522540760743416032133120,
    -589810626422488276341907508897685018586276270899278886718241804973157091009479311360,
    -219922434573016479699592762019836969941423573019884447884704604063157232254100439040,
    -77406511661300955840113627163433804846635862766932135976211423960535792537980370944,
    -25653594594702269867420777002760897481955309078922906463705182738414487780408164352,
    -7983196406849922610804302729222142235728671245341525984622531647188475564492062720,
    -2325503551732376555385713542934028349168781386413032778247151980623624456011513856,
    -631906649640653199528816039137321933549161890003083977223264288624217166694055936,
    -159538211418559107407168761156418698688964586415917981854925209376410476696567808,
    -37255076968005723994394726424066341506683652503423154651161316798334410451582976,
    -8004714231924597365009503843281132038638217633936769718730087408048018647154688,
    -1572901853826146346371346395168847764176802039149250983438747251780803912269824,
    -280631785048456735744697628211292174534165026393144148451275047593289187328000,
    -45074483009950775634089474045515995343292970169109530902189212114487538089984,
    -6450144797585045225628745656783170261698737086676993241636099445569389330432,
    -811838527985080009589384900077395090127838871425775453282943572065560559616,
    -88420843698629383474636449266802623310188076430394970291038265481585754112,
    -8157727614367595217811328576887737221976137809995470784197582971685830656,
    -619290642879024045380702500818489465592123350946888236435773182521114624,
    -37093988419089892372072074595638262088637346320752295152191857261281280,
    -1641008208763524207063899211789166024923237895963807511536555511513088,
    -47563997570068661416515265690652575876017503564334310431652193501184,
    -675521617729515684892265292788928353187570005651685720527512535040],
   [0,18,1626480,20003416902,4761795316824,622053224409060,59306152376881224,4537381148837496414,
    288286095962732094144,15464645740829716975260,709861636867674011227704,28253672081823248473681350,
    987663019793770304607469248,30683544148289036906608784868,856118872458830607497534309976,
    21651304468271060900298397600674,500270776524766775147633822573280,10633327728279154962118431374118906,
    209140159195764603512788827333251160,3825809877929470151491568621447527284,
    65380613412281319328971118648808154312,1047834455012693700895041021822256326864,
    15802644286111041769023283399320511289952,224939656410229727391305144238832043371584,
    3030157610333018910344951542214702324982144,38723228526679279504664915153096836065202176,
    470465751313821525071346396903934694630780928,5444915169455339416494301263125691627068473344,
    60137175860658156585023102554227903698440372224,634894166239644907682640506813200746311550468096,
    6416927025778802639652904133555267622578817171456,62177245540589830881926621753799144102224991387648,
    578337348522682176142748994018600565749605077155840,5170152909571247421432178105685549088037158242353152,
    44472248635465112090451202251605268418042484733247488,368465669222828791127388849149585810037267982609022976,
    2943447685601475944520741760838410725501517862893780992,
    22691804492609317537856008087741027325801873123624091648,
    168971095113224525258983211633335452014078713061456216064,
    1216300503282710852602341057366473185161846932364519800832,
    8470084663789948608913880510554707875321869233349145395200,
    57104035840833922232910799964196621992273606239468073779200,
    372969837987670288672553264698253807027725642423601989681152,
    2361496431439746041082024834650517171972041502769737281568768,
    14503427621134898051174131282785920944737027638069272976031744,
    86451435521168107633153357486565869669932223297112874191683584,
    500410758826942912411092859962639451893883969899850243176923136,
    2814204857798622914024158248586798390262599886949868981299707904,
    15383992016002416708197009758551665549451841930609202639306489856,
    81783337017200516975817683561273095397860692600740336653282836480,
    422990294042606913629362649511062926126527617470009361710146650112,
    2129329433001687446506204037269832294290619808460105136624501784576,
    10436851934234222322274431348552073374022896178940910431111233929216,
    49827422766998100179467468287766195405051124728194099202236629385216,
    231786797396805325262892341911686769847068864953958880987372914212864,
    1050923068146392079476242744236854223248244221441182149690216155185152,
    4645660659588543058308420222397794241093643779072625815657886999642112,
    20028240024294704455457818252361507675405317853156135714358567528038400,
    84231305222964449685309384295597145263236354113724879257453554298781696,
    345659798522945130271329404797746861854253568878478718058745654973300736,
    1384428669783620595402850496394591004608796920059049200670378015150047232,
    5412939211825084402987422379197637482495088200236005277379589471004000256,
    20664448600224117677025697298552394661107954306882952328400328932968103936,
    77041126752368778904728720063391644536836271610115474213941592232854290432,
    280544861712596771694793420741948375240857167101512104698849370206485086208,
    997994793813547577393569106713659825128122479090462502772893959461372166144,
    3468632723567247458667531224410901604868788153331904580288039903126173515776,
    11779923058759836180639822623471566677579133337166484100734492079385344999424,
    39095119252646812877671897097031707499598791087604875034615253790196846559232,
    126803670941982407109565866434873392795013988887520300663340097539009866104832,
    401970656228388442060828956754811394442407948083134322746654809720215398514688,
    1245444009439114873240505811374022647370709873774792725865581554443726306148352,
    3771590961248588720312915221600175116252113176985952215222043185372071020462080,
    11163144908880688505462927292042855420838073740373207291527735234278131949895680,
    32291451840303080769629031991720213261285814070985054281640480492315534033944576,
    91282906462915037344241201037683248268981013538507602896413818760915429279924224,
    252136655695494902443880590324252636367302034456202891411407512898909961103343616,
    680376982466814086207966382677285570639098184102377510466613515969232069822775296,
    1793194017024502506487267442996251802217129883814308825708608886649781135511388160,
    4614608732031476694732757043486693027049876563577459008800770734957855520306757632,
    11590437231783942179410321300968201487932472913980098865258760802032966055902576640,
    28398857831669424658738829617072543165030807807035061001282845111280595208822063104,
    67835051489389445587056820435486353921499960354390525476875826637976390867997425664,
    157831307742719140428065882496074609650394318170278782577486631740114172764928081920,
    357305426868463995222380368052510941601601802140286734459316762454939320850772393984,
    785886489163458243520321396261914639714309534604447035282583353468409197803820023808,
    1676086546113524116633254006936279294067130253320067229059165017524304340721600561152,
    3456665905284003207446826306511852776778557109062020442889926643372875073035354243072,
    6866333273163885517738313437985890083767142512344676826081919069422808712209168859136,
    13058800118309662566863608730481157052500955554240777985122786045009949874270750375936,
    23551051986415094826131105150060332858631440277004863177260998910559748294278910050304,
    39597086081587472717780334224602642519894457811323043661317715914215117628332543311872,
    59962861543775484223022568525724365163229631942710302674119489367291123513628790095872,
    74806221175464567356046959343709567498607797830517693874206995063273020582843746615296,
    50848988948607690333217141418858172840050900925864396943666270194501952117187442376704,
    -101697978492880821357505200640079497880973305377028254297350779521528283364445887922176,
    -598449770369995383136633809168162718534715264963465882286157077517794873515418033586176,
    -1918811570548838443881517527120288510963569832921129997931913034334573582095244039553024,
    -5068427018887018424556255673264434582867933045219730009029394809901092581482587884617728,
    -12058138614495710651757379468047429434854574460976920928194340158694869628187196398764032,
    -26744422632173634189906532253890087815905538562025714739979495052288215349865329750704128,
    -56249002148441462385320401963317461668210855121940632885603157772511070378857752216731648,
    -113268028333313549931350694980828931339858848354896567132505193111987726789188755906363392,
    -219688015684195085465431605840521568742023358982042439566017490977251071038849703812792320,
    -412030855499734074397821200965649920110890992507621389714137957795172410432778367332777984,
    -749323790407628317639510891510816481208801270306974170548992285833408474907860403509788672,
    -1323984970651608674297830242528321760531334685850718166841765190703709589920284264917630976,
    -2276166622485314286023111178151729794302757519010673362351417103525681236168175559219609600,
    -3811630176614023690970642299106449124095448949854656244532519424103748209866871194075004928,
    -6222568609149836744894487645842488648611687593727495543161685137831248735116430609326538752,
    -9909796798899903595637780950173217735684147419681062552768657901207934329673889592951963648,
    -15403419327313425883571388885757486123455748538297060439063393993357885804347006522524434432,
    -23377575128076529333940953757969010700331954701671374845698972989151601168046205452546998272,
    -34653398120797850492871436630750424294485809206829309361379272330402901858733974643026165760,
    -50183308575658109858625030482922279453693546666005476944421258550659278716420998130432999424,
    -71009653585180617594287819616890753402386113939971332979124512984496351679343715199337103360,
    -98192061023677491721598538871125387426193454272566526221023020562193985774846696107244781568,
    -132701059599229701094882434821417428985834825311310876447821139107139160577590080104078245888,
    -175280661353928266805873944327699976887195413321564387488996106134614502834178955404577341440,
    -226289361316472852486843688924167578808039366289508047499510740740884243260546647890065358848,
    -285536481068522857412723490132921800976950746387449414718158337783288301295609455216695443456,
    -352137526747465280827644621956425262542909001545908168323359951095840136971076965511999782912,
    -424416454072559285673728242247799486330499170360454981263088536149625004416443544680345370624,
    -499882654989688671176385632713399061441041511114937620267735302923640987822481462787575906304,
    -575304829359376514641487331116267758810860744580061375664107935819159131329209313676352290816,
    -646892412563408391019336261066410126875991779826745356902997573619704895298930160134686507008,
    -710578986674539483334783303680098237837098023800669229459545372060386906989369631870426284032,
    -762383613617767358640405276270258729099447659273943052054262245177345562619072462291172589568,
    -798808872947610964252615116274095735088666949807391700014506850812618064792914267521230569472,
    -817222496568540171194196635496512550077789965653530979838441434873224081680879128082907136000,
    -816166189040576334528120876090921266435877027670335185566446846583584432457294404320244006912,
    -795542258998707406710356361124399379767014623860307750196923414216955416115049188599078584320,
    -756645594393778021134812031178890002398286717117720939083592224748078016643627177099313283072,
    -702032479123609601812671344017086581309519374833797563499162661376118008306895013712446357504,
    -635244135080353779438303532730252962435778728460838365996062760536082729288814895549950984192,
    -560426282582857663472740725144419444118153809990858543887362936040728685021980409206008709120,
    -481901607620500928786847373974539844168734257692006488004580802389930442076943667347939393536,
    -403756748015313122646644988088606190930093763176628610071702237751448863725895515859033522176,
    -329498727178416658612297089887398416202825641020915890602110468445439112087644944767524012032,
    -261819719557262565889372359387623820734334680830659075280877159858931544284348845521895424000,
    -202487621144481593990808895354754803782512395602370746497425425366349692383522543744455802880,
    -152357952349753539214199750847002678410150012522256898107104832429392191178330522494770872320,
    -111484558966169126520156365497778332686787949788861379735756270105603333454429475038598004736,
    -79295393192532438015762355806356100126547495906002003240893155246435955442461356338437947392,
    -54796395292291686810360896794471402617474709427487009175417481935536363399668700512526532608,
    -36770309327920500449804556238914159625095345153658449505239865682138800674070877158728794112,
    -23945947033225740389558354323122164696946430195231527768388922971988186963076409451373133824,
    -15124182916208605215856442228211140823339013921638927417262510472832150715782256603686764544,
    -9257242198845368955194165576171394857516941107938486135121491029116944059766456282158989312,
    -5485804434195365549176128152195877113341766292823817250332458274223196713753719371003330560,
    -3143244652242735259493677016869075413881571761152771561506252560439720187127406584194400256,
    -1738031721403630686229644193522003586684783423555861229312876765871407879367607952749887488,
    -924587084096776590824698956428969078773893737245752297030142976485182949863827213761118208,
    -470737046766847236295307438174065668625518818152032518995814524679921980430590051652468736,
    -227195583785801335063414256888513153568905754026007915584556106958185624381513348738449408,
    -101989194499174815883610299340030553666950289467549506620932024530869865076114193333092352,
    -40776535836419286304471405261667823185232938575699229602222696352847795335525456387506176,
    -12746065146492636610660562089152601023560443285008152663454259593604696452412559780216832,
    -1127315071177582453144669384630901494904124529613464207490318977966761531908323025092608,
    2837220187974802746539514261862810739136278207030241832801977993847105706652771412869120,
    3523260267949653917589845732228624176974452838927493381371882458370492959152476354772992,
    3006718614291241123302202562774407858967809047208496456594004184219853790980994024603648,
    2204581020562136900812026303296358394699104692526336601412394519083380376106871119937536,
    1475089658724575324368372797497747913094277061730868415614315176862313702890815805718528,
    922136242087907901831281126073059725544781635045579574519085171889316536059351957241856,
    544306587850786590880061832814259595260078119365322173109666912036207353588405183184896,
    304852376411479044143170866975417888207893586054380533439950082255243865546510261288960,
    162347228739903184938585309336570930384286506907294467612571794429552556427698432376832,
    82256623621130451438076480756953458645612349824971812155015034799544023864129942978560,
    39641844819388251677261463678305984264362905260757604332299678579712216596787996131328,
    18157026703088360266728164352726851721726039627878590579365229952737792311741124706304,
    7894603792006195866741760011018503379573525636855552786318003377877618084401922441216,
    3253630476126637971201242511412929017973668127904449283868690453951498857208333991936,
    1268823195744717719744913439145114804310249832119090813054185495332706152503526293504,
    467260655052687585749077540333494794788013907628260208131072219303975121521230217216,
    162126759614684486890669029073021517631646621197235986594446947429915233962774495232,
    52865218632406684922506976454333642177225732495984927198360657240888060007422099456,
    16152537493343418088766059236643420195704300139236042527590751636005198297269534720,
    4609272359772843889094441032376952483133422128023387802999719545430727811271753728,
    1223798694949964457918628277857571001150712194109686132382624220626526147262283776,
    301022417510596906802915581349233594744983742353324108927116808819019614139711488,
    68254694305265082499376095306780821261288448405818843891087439835873733865635840,
    14183527973339556689265690937891113282567917537643190660166828699524279390175232,
    2682711846911300374056892042683189254446912807659644050452835601653304427282432,
    458078601070194598787583429798790539201471746251416169511030879644907363893248,
    69912661670355743658997929033281671109135727280091984213495073230119212417024,
    9420225281535879061504953265006462503008828718216576824701036369390344339456,
    1103185023401380524939458243373818211794221385500637224276751229095113654272,
    109999440277799649614144639435907510563194504859728798714136653974585999360,
    9079845929832018049850193119001502904892534723696491604505320789356052480,
    595670416756960952858543745138253059672076533486760785864282956730728448,
    29118172722390234846907825459086614106412106285521423885701889577189376,
    942795122164250722441602759272407547485208177757578871016492955074560,
    15164970000272234884500195986448542253920893737679072020620780765184])
private def btable : List Pair := [brow1,brow2,brow3,brow4,brow5,brow6,brow7,brow8,brow9,brow10,brow11,brow12,brow13,brow14]
private def radix : ℕ := 2^400
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
private theorem bStep1 :
    (sameValue radix (stepExpr parsB 0 (parsB.a,parsB.b)).1 (atom brow1.1) &&
     sameValue radix (stepExpr parsB 0 (parsB.a,parsB.b)).2 (atom brow1.2))=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
private theorem bStep2 :
    (sameValue radix (stepExpr parsB 1 brow1).1 (atom brow2.1) &&
     sameValue radix (stepExpr parsB 1 brow1).2 (atom brow2.2))=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
private theorem bStep3 :
    (sameValue radix (stepExpr parsB 2 brow2).1 (atom brow3.1) &&
     sameValue radix (stepExpr parsB 2 brow2).2 (atom brow3.2))=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
private theorem bStep4 :
    (sameValue radix (stepExpr parsB 3 brow3).1 (atom brow4.1) &&
     sameValue radix (stepExpr parsB 3 brow3).2 (atom brow4.2))=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
private theorem bStep5 :
    (sameValue radix (stepExpr parsB 4 brow4).1 (atom brow5.1) &&
     sameValue radix (stepExpr parsB 4 brow4).2 (atom brow5.2))=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
private theorem bStep6 :
    (sameValue radix (stepExpr parsB 5 brow5).1 (atom brow6.1) &&
     sameValue radix (stepExpr parsB 5 brow5).2 (atom brow6.2))=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
private theorem bStep7 :
    (sameValue radix (stepExpr parsB 6 brow6).1 (atom brow7.1) &&
     sameValue radix (stepExpr parsB 6 brow6).2 (atom brow7.2))=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
private theorem bStep8 :
    (sameValue radix (stepExpr parsB 7 brow7).1 (atom brow8.1) &&
     sameValue radix (stepExpr parsB 7 brow7).2 (atom brow8.2))=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
private theorem bStep9 :
    (sameValue radix (stepExpr parsB 8 brow8).1 (atom brow9.1) &&
     sameValue radix (stepExpr parsB 8 brow8).2 (atom brow9.2))=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
private theorem bStep10 :
    (sameValue radix (stepExpr parsB 9 brow9).1 (atom brow10.1) &&
     sameValue radix (stepExpr parsB 9 brow9).2 (atom brow10.2))=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
private theorem bStep11 :
    (sameValue radix (stepExpr parsB 10 brow10).1 (atom brow11.1) &&
     sameValue radix (stepExpr parsB 10 brow10).2 (atom brow11.2))=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
private theorem bStep12 :
    (sameValue radix (stepExpr parsB 11 brow11).1 (atom brow12.1) &&
     sameValue radix (stepExpr parsB 11 brow11).2 (atom brow12.2))=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
private theorem bStep13 :
    (sameValue radix (stepExpr parsB 12 brow12).1 (atom brow13.1) &&
     sameValue radix (stepExpr parsB 12 brow12).2 (atom brow13.2))=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
private theorem bStep14 :
    (sameValue radix (stepExpr parsB 13 brow13).1 (atom brow14.1) &&
     sameValue radix (stepExpr parsB 13 brow13).2 (atom brow14.2))=true := by decide +kernel
private theorem table_step {base : ℕ} {c : Params} {n : ℕ} {v w : Pair} {ws : List Pair}
    (step : (sameValue base (stepExpr c n v).1 (atom w.1) &&
      sameValue base (stepExpr c n v).2 (atom w.2))=true)
    (tail : tableCheck base c (n+1) w ws=true) : tableCheck base c n v (w::ws)=true := by
  simpa only [tableCheck,step,Bool.true_and] using tail

private theorem bTable_ok : tableCheck radix parsB 0 (parsB.a,parsB.b) btable=true := by
  unfold btable
  refine table_step (base:=radix) (c:=parsB) (n:=0) (v:=(parsB.a,parsB.b)) (w:=brow1) bStep1 ?_
  refine table_step (base:=radix) (c:=parsB) (n:=1) (v:=brow1) (w:=brow2) bStep2 ?_
  refine table_step (base:=radix) (c:=parsB) (n:=2) (v:=brow2) (w:=brow3) bStep3 ?_
  refine table_step (base:=radix) (c:=parsB) (n:=3) (v:=brow3) (w:=brow4) bStep4 ?_
  refine table_step (base:=radix) (c:=parsB) (n:=4) (v:=brow4) (w:=brow5) bStep5 ?_
  refine table_step (base:=radix) (c:=parsB) (n:=5) (v:=brow5) (w:=brow6) bStep6 ?_
  refine table_step (base:=radix) (c:=parsB) (n:=6) (v:=brow6) (w:=brow7) bStep7 ?_
  refine table_step (base:=radix) (c:=parsB) (n:=7) (v:=brow7) (w:=brow8) bStep8 ?_
  refine table_step (base:=radix) (c:=parsB) (n:=8) (v:=brow8) (w:=brow9) bStep9 ?_
  refine table_step (base:=radix) (c:=parsB) (n:=9) (v:=brow9) (w:=brow10) bStep10 ?_
  refine table_step (base:=radix) (c:=parsB) (n:=10) (v:=brow10) (w:=brow11) bStep11 ?_
  refine table_step (base:=radix) (c:=parsB) (n:=11) (v:=brow11) (w:=brow12) bStep12 ?_
  refine table_step (base:=radix) (c:=parsB) (n:=12) (v:=brow12) (w:=brow13) bStep13 ?_
  refine table_step (base:=radix) (c:=parsB) (n:=13) (v:=brow13) (w:=brow14) bStep14 ?_
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem b_zero : let z := sumExpr parsB opsB ((parsB.a,parsB.b)::btable)
    sameValue radix z.1 (atom [])=true ∧ sameValue radix z.2 (atom [])=true := by decide +kernel
theorem relationB : applyO opsB Cgf=0 := by
  let z := beta
  have he : eval parsB.den = cden X ∧ eval parsB.d = db X ∧
      eval parsB.p = pb X ∧ eval parsB.q = qb X := by
    refine ⟨?_,?_,?_,?_⟩ <;> norm_num [parsB,eval,val,cden,db,pb,qb]
    all_goals ring
  apply annihilates_table radix parsB opsB btable (F.subst z) (J.subst z)
  · simpa only [he.2.1,he.2.2.1,he.2.2.2,z] using beta_system
  · rw [he.1,c_spec]
    norm_num [cnum,parsB,eval,val,z]
    ring
  · rw [he.1]; intro h; have := congrArg constantCoeff h; norm_num [cden,map_ofNat] at this
  · rw [show eval (l parsB)=eval parsB.den*eval parsB.d from val_mul _ _ _,he.1,he.2.1]
    intro h; have := congrArg constantCoeff h; norm_num [cden,db,map_ofNat] at this
  · rfl
  · exact bTable_ok
  · exact b_zero
end ArrayDecomposition.Cert

/-! ## The literal order-two recurrence -/

namespace ArrayDecomposition.Cert
open PowerSeries
def opA {R : Type*} [CommRing R] (x : R) (v : ℕ → R) := (8*x^2*(x+1)*(19683*x^6+301806*x^5+1826145*x^4+5581710*x^3+9106992*x^2+7537104*x+2468480))*v 0+((x+1)*(137781*x^8+1935495*x^7+10394811*x^6+27054405*x^5+35784504*x^4+22887900*x^3+5519024*x^2-82560*x+44800))*v 1+(-x*(x+2)*(x+5)*(19683*x^6+183708*x^5+612360*x^4+901530*x^3+595917*x^2+154602*x+680))*v 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem recA (y : QSeries) (hy : applyO opsA y=0) (n : ℕ) :
    opA (n:ℚ) (fun j => coeff (n+j+3) y)=0 := by
  have h := coeff_op opsA y (n+2+3) 2 (by omega) (by
    intro p hp
    have e : opsA.all (fun p => decide (p.length≤2+1))=true := by decide
    exact of_decide_eq_true ((List.all_eq_true.mp e) p hp))
  rw [hy,map_zero] at h
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.reduceAdd] at h
  simp only [show col 0 opsA=[0,-264280800,731028280,-839628644,529291854,-201841227,47934180,-6950286,564246,-19683] from rfl,
    show col 1 opsA=[70237440,-301669824,247628960,203962220,-454129200,320683293,-119682360,25347330,-2886840,137781] from rfl,
    show col 2 opsA=[-6007680,19784928,-4709984,-38041016,45190656,-13412952,-7239456,6316056,-1679616,157464] from rfl,
    show n+2+3-0=n+2+3 by omega,
    show n+2+3-1=n+1+3 by omega,
    show n+2+3-2=n+0+3 by omega,val,Int.cast_ofNat,Int.cast_zero,Int.cast_neg,Nat.cast_add,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at h
  unfold opA
  linear_combination -h
end ArrayDecomposition.Cert

/-! ## The literal order-five recurrence -/

namespace ArrayDecomposition.Cert
open PowerSeries
def opB {R : Type*} [CommRing R] (x : R) (v : ℕ → R) := (32*x*(x-1)*(x+2)*(81*x^11+3969*x^10+80595*x^9+900045*x^8+6145308*x^7+26846442*x^6+75944865*x^5+136900155*x^4+149491611*x^3+88337789*x^2+20788340*x-571200))*v 0+(4536*x^14+225504*x^13+4681152*x^12+53764992*x^11+378823608*x^10+1703189952*x^9+4867849896*x^8+8283948336*x^7+6286919856*x^6-3294213056*x^5-10687863048*x^4-7542301328*x^3-1498492800*x^2-30636800*x-182784000)*v 1+(1620*x^14+81324*x^13+1724652*x^12+20416644*x^11+149253840*x^10+699660432*x^9+2094453276*x^8+3763249332*x^7+3126834180*x^6-1254497156*x^5-5078314928*x^4-3809492976*x^3-742983040*x^2+96876800*x-43008000)*v 2+(-810*x^14-39528*x^13-799308*x^12-8875872*x^11-59973750*x^10-256026384*x^9-684447294*x^8-1054062276*x^7-613011120*x^6+672802912*x^5+1377515402*x^4+787858748*x^3+88236880*x^2-17203200*x+16128000)*v 3+((-x-4)*(567*x^13+26163*x^12+495315*x^11+5068305*x^10+30808566*x^9+114064164*x^8+248358045*x^7+265660125*x^6-12608283*x^5-341256577*x^4-306757610*x^3-72525380*x^2+11479400*x+336000))*v 4+((-x-1)*(x+5)*(x+8)*(81*x^11+3078*x^10+45360*x^9+339930*x^8+1396818*x^7+3056634*x^6+2707365*x^5-1558380*x^4-4598874*x^3-2065612*x^2+136000*x-33600))*v 5
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem recB (y : QSeries) (hy : applyO opsB y=0) (n : ℕ) :
    opB (n:ℚ) (fun j => coeff (n+j+3) y)=0 := by
  have h := coeff_op opsB y (n+5+3) 5 (by omega) (by
    intro p hp
    have e : opsB.all (fun p => decide (p.length≤5+1))=true := by decide
    exact of_decide_eq_true ((List.all_eq_true.mp e) p hp))
  rw [hy,map_zero] at h
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.reduceAdd] at h
  simp only [show col 0 opsB=[0,-67564728000,209917075200,-269762327860,191547055434,-83263655780,22650137769,-3556979820,159523557,59758920,-15335838,1831680,-126441,4860,-81] from rfl,
    show col 1 opsB=[1033401600,38906809920,-15935483872,-113014610020,182182977676,-132000339515,55643605077,-14446810695,2180974173,-116368290,-22262688,5475465,-540999,27135,-567] from rfl,
    show col 2 opsB=[28946030400,-57611196720,-60161528,63341545100,-49064032534,8376643792,7539303576,-5391302820,1644898218,-267220584,17749962,1365120,-369684,28512,-810] from rfl,
    show col 3 opsB=[1338624000,-6980352000,3668642400,5893341584,-5703483528,57027244,1633027260,-571717908,-70291164,88461432,-21806280,1809324,124092,-32076,1620] from rfl,
    show col 4 opsB=[877363200,-4924224000,7792491584,-3452570128,-3556515080,4884077248,-1783362192,-251031504,348366120,-69947136,-8787528,4828032,-440640,-28512,4536] from rfl,
    show col 5 opsB=[-103219200,108057600,102935296,-224240896,377483072,-428225984,115220640,116291712,-68935584,-1383552,6823872,-599616,-230688,20736,2592] from rfl,
    show n+5+3-0=n+5+3 by omega,
    show n+5+3-1=n+4+3 by omega,
    show n+5+3-2=n+3+3 by omega,
    show n+5+3-3=n+2+3 by omega,
    show n+5+3-4=n+1+3 by omega,
    show n+5+3-5=n+0+3 by omega,val,Int.cast_ofNat,Int.cast_zero,Int.cast_neg,Nat.cast_add,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at h
  unfold opB
  linear_combination -h
end ArrayDecomposition.Cert

/-! ## The two-step rational recurrence -/

namespace ArrayDecomposition
open PowerSeries
lemma rational_recurrence (n : ℕ) (hn : 1≤n) : -4*rSeq n+rSeq (n+2)=0 := by
  have h := congrArg (coeff (n+2)) r_spec
  have ld : rden (X:QSeries)=C 4*X^2-1 := by simp only [rden,map_ofNat]; ring
  have rn : rnum (X:QSeries)=C 660*X^2-C 720*X+C 555 := by simp only [rnum,map_ofNat]; ring
  rw [ld,rn,sub_mul,one_mul,mul_assoc,map_sub,coeff_C_mul,coeff_X_pow_mul',
    map_add,map_sub,coeff_C_mul,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at h
  simp [show n≠0 by omega] at h
  have hh : -4*(rSeq n:ℚ)+(rSeq (n+2):ℚ)=0 := by rw [rSeq_cast,rSeq_cast]; linarith
  exact_mod_cast hh
end ArrayDecomposition

/-! ## Transfer back to the integer sequences -/

namespace ArrayDecomposition
open PowerSeries
theorem of_second_operator (hB : Cert.applyO Cert.opsB Cgf=0) : OMA.R_oeis_a264946_R1.H1 := by
  refine ⟨rSeq,bSeq,cSeq,branch_seeds.1,branch_seeds.2,?_⟩
  intro n hn
  refine ⟨by unfold cSeq; ring,rational_recurrence n hn,?_,?_⟩
  · change Cert.opA (n:ℤ) (fun j => bSeq (n+j))=0
    have h : Cert.opA (n:ℚ) (fun j => (bSeq (n+j):ℚ))=0 := by
      simpa only [bSeq_cast] using Cert.recA Bgf Cert.relationA n
    apply Int.cast_injective (α := ℚ)
    simpa only [Cert.opA,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_neg,
      Int.cast_natCast,Int.cast_ofNat,Int.cast_zero,Int.cast_one] using h
  · change Cert.opB (n:ℤ) (fun j => cSeq (n+j))=0
    have hc (j : ℕ) : (cSeq (n+j):ℚ)=coeff (n+j+3) Cgf := cSeq_cast _ (by omega)
    have h : Cert.opB (n:ℚ) (fun j => (cSeq (n+j):ℚ))=0 := by
      simpa only [hc] using Cert.recB Cgf hB n
    apply Int.cast_injective (α := ℚ)
    simpa only [Cert.opB,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_neg,
      Int.cast_natCast,Int.cast_ofNat,Int.cast_zero,Int.cast_one] using h
end ArrayDecomposition

/-! ## The original OMA decomposition -/

namespace ArrayDecomposition
theorem original : OMA.R_oeis_a264946_R1.H1 := of_second_operator Cert.relationB
end ArrayDecomposition

theorem OMA.solution : OMA.R_oeis_a264946_R1.H1 := ArrayDecomposition.original
