import OMAReductions.R_mo_444983_R1
import Mathlib

/-!
# Folded Frobenius coordinates and a truncated square
Credit: @qtyan0721. Parent reduction by @masmt555.

Two finite scalar tests suffice. The first uses odd powers of doubled
Frobenius radii, ignoring which side they occur on. Once the folded data
agree, only radii occurring on exactly one side can matter. For s such
radii, it suffices to recover coefficients through degree s-2 of the
square of the signed moment series. No choice of orientation is needed
in either test. The proof of sufficiency is unconditional. Deriving
the tests from the deletion code remains open.
-/

namespace OMA.R_mo_444983_R1_H3_R3
open Finset YoungDiagram

private lemma uniqueMoments (S : Finset ℕ) (x : ℕ → ℤ) (inj : Function.Injective x)
    (w : ℕ → ℤ) (mom : ∀ j < S.card, ∑ k ∈ S, w k * x k ^ j = 0) :
    ∀ k ∈ S, w k = 0 := by
  induction S using Finset.strongInductionOn generalizing w with
  | _ S ih =>
    intro k hk
    by_cases h : ∀ a ∈ S, a = k
    · have e : S = {k} := by ext a; simp; exact ⟨h a, fun e => e.symm ▸ hk⟩
      have t := mom 0 (card_pos.mpr ⟨k,hk⟩)
      simpa [e] using t
    push Not at h
    obtain ⟨a,ha,ne⟩ := h
    have t := ih (S.erase a) (erase_ssubset ha) (fun i => w i * (x i - x a))
    have v : w k * (x k - x a) = 0 := by
      apply t _ k (mem_erase.mpr ⟨Ne.symm ne,hk⟩)
      intro j hj
      rw [card_erase_of_mem ha] at hj
      have er := sum_erase_add _ (fun i => w i * (x i - x a) * x i ^ j) ha
      simp only [sub_self,mul_zero,zero_mul,add_zero] at er
      rw [er]
      calc
        _ = (∑ i ∈ S, w i * x i ^ (j+1)) - (∑ i ∈ S, w i * x i ^ j) * x a := by
          rw [sum_mul, ← sum_sub_distrib]
          exact sum_congr rfl fun i _ => by rw [pow_succ]; ring
        _ = 0 := by rw [mom _ (by omega), mom _ (by omega)]; ring
    exact (mul_eq_zero.mp v).resolve_right (sub_ne_zero.mpr (inj.ne (Ne.symm ne)))

private lemma firstMoment (S : Finset ℕ) (x : ℕ → ℤ) (inj : Function.Injective x)
    (w : ℕ → ℤ) (h : ∃ k ∈ S, w k ≠ 0) :
    let f := fun j : ℕ => ∑ k ∈ S, w k * x k ^ j
    ∃ i < (S.filter fun k => w k ≠ 0).card, f i ≠ 0 ∧ ∀ j < i, f j = 0 := by
  classical
  intro f
  let T := S.filter fun k => w k ≠ 0
  have ex : ∃ i, i < T.card ∧ f i ≠ 0 := by
    by_contra! bad
    obtain ⟨k,hk,ne⟩ := h
    apply ne
    apply uniqueMoments T x inj w _ k (mem_filter.mpr ⟨hk,ne⟩)
    intro j hj
    rw [← bad j hj]
    exact sum_subset (filter_subset _ _) fun a ha hn => by
      have e : w a = 0 := by by_contra hh; exact hn (mem_filter.mpr ⟨ha,hh⟩)
      simp [e]
  obtain ⟨lt,ne⟩ := Nat.find_spec ex
  exact ⟨_,lt,ne,fun j hj => by
    by_contra hne
    exact Nat.find_min ex hj ⟨hj.trans lt,hne⟩⟩

private lemma squareDiff (p q : ℕ → ℤ) (d : ℕ) :
    (∑ j ∈ range (d+1), (p j - q j) * (p (d-j) + q (d-j))) =
    (∑ j ∈ range (d+1), p j * p (d-j)) - ∑ j ∈ range (d+1), q j * q (d-j) := by
  have rev : (∑ j ∈ range (d+1), p j * q (d-j)) =
      ∑ j ∈ range (d+1), q j * p (d-j) := by
    rw [← sum_range_reflect (fun j => p j * q (d-j)) (d+1)]
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [show d+1-1-j = d-j by omega, show d-(d-j)=j by omega, mul_comm]
  simp only [sub_mul,mul_add,sum_sub_distrib,sum_add_distrib]
  rw [rev]
  ring

private lemma phase (S : Finset ℕ) (x : ℕ → ℤ) (inj : Function.Injective x)
    (a b : ℕ → ℤ) (sign : ∀ k ∈ S, b k = a k ∨ b k = -a k)
    (sq : let M := fun (w : ℕ → ℤ) (j : ℕ) => ∑ k ∈ S, w k * x k ^ j
          ∀ d : ℕ, d+2 ≤ S.card →
           (∑ j ∈ range (d+1), M a j * M a (d-j)) =
            ∑ j ∈ range (d+1), M b j * M b (d-j)) :
    (∀ k ∈ S, b k = a k) ∨ ∀ k ∈ S, b k = -a k := by
  by_contra! bad
  obtain ⟨⟨r,hr,dr⟩,t,ht,dt⟩ := bad
  let f := fun k => a k - b k
  let g := fun k => a k + b k
  let M := fun (w : ℕ → ℤ) (j : ℕ) => ∑ k ∈ S, w k * x k ^ j
  obtain ⟨i,hi,ni,zi⟩ := firstMoment S x inj f ⟨r,hr,by unfold f; omega⟩
  obtain ⟨j,hj,nj,zj⟩ := firstMoment S x inj g ⟨t,ht,by unfold g; omega⟩
  have bound : i+j+2 ≤ S.card := by
    let F := S.filter fun k => f k ≠ 0
    let G := S.filter fun k => g k ≠ 0
    have dis : Disjoint F G := by
      apply disjoint_left.mpr
      intro k h k'
      obtain ⟨hk,nf⟩ := mem_filter.mp h
      have ng := (mem_filter.mp k').2
      unfold f at nf
      unfold g at ng
      rcases sign k hk with e|e <;> omega
    have sub : F ∪ G ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
    have tot := card_le_card sub
    rw [card_union_of_disjoint dis] at tot
    change i < F.card at hi
    change j < G.card at hj
    omega
  have van : (∑ h ∈ range (i+j+1), M f h * M g (i+j-h)) = 0 := by
    have mf (k) : M f k = M a k - M b k := by simp [M,f,sub_mul,sum_sub_distrib]
    have mg (k) : M g k = M a k + M b k := by simp [M,g,add_mul,sum_add_distrib]
    simp_rw [mf, mg]
    rw [squareDiff]
    exact sub_eq_zero.mpr (sq _ bound)
  rw [sum_eq_single_of_mem i (mem_range.mpr (by omega))] at van
  · rw [show i+j-i=j by omega] at van
    exact mul_ne_zero ni nj van
  · intro h hmem ne
    rw [mem_range] at hmem
    rcases lt_or_gt_of_ne ne with e|e
    · exact mul_eq_zero_of_left (zi h e) _
    · exact mul_eq_zero_of_right _ (zj _ (by omega))

private lemma armMem (D : YoungDiagram) (k : ℕ) :
    k ∈ (D.cells.filter fun p => p.1 = p.2).image (fun p => D.rowLen p.1 - p.1 - 1) ↔
    ∃ i : ℕ, D.rowLen i = i+k+1 := by
  constructor
  · intro h
    obtain ⟨⟨i,j⟩,h,e⟩ := mem_image.mp h
    simp only [mem_filter,mem_cells,mem_iff_lt_rowLen] at h
    simp only at e
    exact ⟨i,by omega⟩
  · rintro ⟨i,e⟩
    exact mem_image.mpr ⟨(i,i),by simp [mem_iff_lt_rowLen,e],by simp only; omega⟩

private lemma upper (D E : YoungDiagram)
    (same : ∀ k : ℕ, (∃ i, D.rowLen i = i+k+1) ↔ (∃ i, E.rowLen i = i+k+1)) :
    ∀ i j : ℕ, i ≤ j → ((i,j) ∈ D ↔ (i,j) ∈ E) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro j le
    rw [mem_iff_lt_rowLen,mem_iff_lt_rowLen]
    by_contra bad
    have prev (k) (lt : k < i) : ∀ l, k ≤ l → (l < D.rowLen k ↔ l < E.rowLen k) := by
      intro l kl
      simpa only [mem_iff_lt_rowLen] using ih k lt l kl
    by_cases d : j < D.rowLen i
    · obtain ⟨k,e⟩ := (same (D.rowLen i-i-1)).mp ⟨i, by omega⟩
      by_cases lt : k < i
      · have u := D.rowLen_anti k i lt.le
        have v := prev k lt (E.rowLen k) (by omega)
        omega
      · have u := E.rowLen_anti i k (by omega)
        omega
    · obtain ⟨k,e⟩ := (same (E.rowLen i-i-1)).mpr ⟨i, by omega⟩
      by_cases lt : k < i
      · have u := E.rowLen_anti k i lt.le
        have v := prev k lt (D.rowLen k) (by omega)
        omega
      · have u := D.rowLen_anti i k (by omega)
        omega

private lemma recover (D E : YoungDiagram) :
    let A := fun (X : YoungDiagram) =>
      (X.cells.filter fun p => p.1 = p.2).image (fun p => X.rowLen p.1 - p.1 - 1)
    A D = A E → A D.transpose = A E.transpose → D = E := by
  intro A h g
  have same (U V : YoungDiagram) (e : A U = A V) (i j : ℕ) (le : i ≤ j) :
      (i,j) ∈ U ↔ (i,j) ∈ V := by
    apply upper U V _ i j le
    intro k
    rw [← armMem, ← armMem]
    change k ∈ A U ↔ k ∈ A V
    rw [e]
  apply SetLike.ext
  rintro ⟨i,j⟩
  rcases le_total i j with le|le
  · exact same D E h i j le
  · simpa only [mem_transpose,Prod.swap_prod_mk] using same _ _ g j i le

private lemma injRadius : Function.Injective (fun k : ℕ => ((2*(k:ℤ)+1)^2)) := by
  intro a b eq
  dsimp at eq
  have h : (2*(a:ℤ)+1-(2*(b:ℤ)+1)) * (2*(a:ℤ)+1+(2*(b:ℤ)+1)) = 0 := by
    linear_combination eq
  rcases mul_eq_zero.mp h with q|q <;> omega

/-- Test odd powers of the unsigned radii up to the size of the mismatch support. -/
def H1 : Prop :=
  let g (μ : YoungDiagram) (k : ℕ) : ℕ :=
    {c : Fin (k+1) → YoungDiagram | c 0=μ ∧ ∀ i : Fin k,
      c i.succ ≤ c i.castSucc ∧ (c i.castSucc).cells.card=(c i.succ).cells.card+1}.ncard
  let code (n : ℕ) (μ : YoungDiagram) : ℕ :=
    Nat.ofDigits (n.factorial+2) ((List.range (n+1)).map (g μ))
  let A := fun (X : YoungDiagram) =>
    (X.cells.filter fun p => p.1 = p.2).image (fun p => X.rowLen p.1 - p.1 - 1)
  let b := fun (X : YoungDiagram) (k : ℕ) => if k ∈ A X then (1:ℤ) else 0
  let F := fun (X : YoungDiagram) k => b X k + b X.transpose k
  let r := fun (k : ℕ) => 2*(k:ℤ)+1
  ∀ n (D E : YoungDiagram), D.cells.card=n → E.cells.card=n →
    2 ≤ g D 1 → 2 ≤ g E 1 → code n D=code n E →
  let T := (A D ∪ A D.transpose ∪ A E ∪ A E.transpose).filter fun k => F D k ≠ F E k
  ∀ j < T.card, (∑ k ∈ T, (F D k - F E k) * r k * (r k ^ 2) ^ j) = 0

/-- Once multiplicities are fixed, test the square only on the singleton radii. -/
def H2 : Prop :=
  let g (μ : YoungDiagram) (k : ℕ) : ℕ :=
    {c : Fin (k+1) → YoungDiagram | c 0=μ ∧ ∀ i : Fin k,
      c i.succ ≤ c i.castSucc ∧ (c i.castSucc).cells.card=(c i.succ).cells.card+1}.ncard
  let code (n : ℕ) (μ : YoungDiagram) : ℕ :=
    Nat.ofDigits (n.factorial+2) ((List.range (n+1)).map (g μ))
  let A := fun (X : YoungDiagram) =>
    (X.cells.filter fun p => p.1 = p.2).image (fun p => X.rowLen p.1 - p.1 - 1)
  let b := fun (X : YoungDiagram) (k : ℕ) => if k ∈ A X then (1:ℤ) else 0
  let F := fun (X : YoungDiagram) k => b X k + b X.transpose k
  let r := fun (k : ℕ) => 2*(k:ℤ)+1
  ∀ n (D E : YoungDiagram), D.cells.card=n → E.cells.card=n →
    2 ≤ g D 1 → 2 ≤ g E 1 → code n D=code n E →
  (∀ k, F D k = F E k) →
  let S := (A D ∪ A D.transpose).filter fun k => F D k = 1
  let w := fun (X : YoungDiagram) k => b X k - b X.transpose k
  let M := fun (X : YoungDiagram) (j : ℕ) => ∑ k ∈ S, w X k * (r k ^ 2) ^ j
  ∀ d : ℕ, d+2 ≤ S.card →
    (∑ j ∈ range (d+1), M D j * M D (d-j)) =
     ∑ j ∈ range (d+1), M E j * M E (d-j)

theorem main : H1 → H2 → OMA.R_mo_444983_R1.H3 := by
  intro fold orient n D E hd he cd ce eq
  let A := fun (X : YoungDiagram) =>
    (X.cells.filter fun p => p.1 = p.2).image (fun p => X.rowLen p.1 - p.1 - 1)
  let b := fun (X : YoungDiagram) (k : ℕ) => if k ∈ A X then (1:ℤ) else 0
  let F := fun (X : YoungDiagram) k => b X k + b X.transpose k
  let r := fun (k : ℕ) => 2*(k:ℤ)+1
  let T := (A D ∪ A D.transpose ∪ A E ∪ A E.transpose).filter fun k => F D k ≠ F E k
  have fm : ∀ k, F D k = F E k := by
    have h := uniqueMoments T (fun k => r k ^ 2) injRadius
      (fun k => (F D k - F E k) * r k) (fold n D E hd he cd ce eq)
    intro k
    by_contra ne
    have u : k ∈ A D ∪ A D.transpose ∪ A E ∪ A E.transpose := by
      by_contra bad
      simp only [mem_union,not_or] at bad
      exact ne (by simp [F,b,bad.1.1.1,bad.1.1.2,bad.1.2,bad.2])
    have z := h k (mem_filter.mpr ⟨u,ne⟩)
    exact (mul_ne_zero (sub_ne_zero.mpr ne) (by unfold r; omega)) z
  let S := (A D ∪ A D.transpose).filter fun k => F D k = 1
  let w := fun (X : YoungDiagram) k => b X k - b X.transpose k
  have dich (k : ℕ) :
      (b E k = b D k ∧ b E.transpose k = b D.transpose k) ∨
      (b E k = b D.transpose k ∧ b E.transpose k = b D k ∧ k ∈ S) := by
    have e := fm k
    simp only [S, mem_filter, mem_union, F, b] at e ⊢
    split_ifs at e ⊢ <;> first | omega | tauto
  have sg (k) (_ : k ∈ S) : w E k = w D k ∨ w E k = -w D k := by
    unfold w
    rcases dich k with h|h <;> omega
  have choice := phase S (fun k => r k ^ 2) injRadius (w D) (w E) sg
    (orient n D E hd he cd ce eq fm)
  have bitEq (X Y : YoungDiagram) (h : ∀ k, b X k = b Y k) : A X = A Y := by
    ext k
    have e := h k
    unfold b at e
    split_ifs at e <;> first | omega | tauto
  rcases choice with same|opp
  · left
    have h (k) : b E k = b D k ∧ b E.transpose k = b D.transpose k := by
      rcases dich k with d|d
      · exact d
      have e := same k d.2.2
      unfold w at e
      omega
    exact recover E D (bitEq _ _ fun k => (h k).1) (bitEq _ _ fun k => (h k).2)
  · right
    have h (k) : b E k = b D.transpose k ∧ b E.transpose k = b D k := by
      by_cases m : k ∈ S
      · have e := opp k m
        have f := fm k
        unfold w at e
        unfold F at f
        omega
      have e := fm k
      simp only [S,mem_filter,mem_union,F,b] at m e ⊢
      split_ifs at m e ⊢ <;> first | omega | tauto
    apply recover E D.transpose (bitEq _ _ fun k => (h k).1)
    rw [transpose_transpose]
    exact bitEq _ _ fun k => (h k).2

end OMA.R_mo_444983_R1_H3_R3
