import OMAReductions.R_oeis_a091508_R2
import Mathlib

-- Reduction oeis-a091508.R2.H1.R1
-- Credit: @William7743 with OpenAI Codex
-- Source: https://oeis.org/A091508
-- Uses: #2810480

/-!
# Recurrent values and their frequencies for Cloitre's sequence

The two questions separate escape to infinity from a possible recurrent
value of zero upper Banach density. The first asks for one value occurring
infinitely often after a low visit. The second asks whether an infinitely
recurring value occupies a positive fraction of arbitrarily long intervals.

For the connection we prove a quantitative packing bound. Write x_i=b n i
in the zero-based convention. In any interval of length N with all values
at least two, the number of visits to {1,...,C} is at most

  C*(C+1)^(2^h) + (N/h+1)*(C-1)

for every positive h. In particular these visits have uniform density zero
on a positive trajectory missing one. After a hit their uniform density
is one half for every positive cutoff, with bounded discrepancy.

The proof develops @vavo's affine coordinates from note 2810480.
Track an interval starting at its minimum and bound the coefficients
by repeated squaring. A short return to the bounded set sufficiently
late would force a smaller value in the same interval. Thus all such
late visits in any block of h steps have distinct values. The new
questions are also necessary, by the lemma necessary below.
-/

namespace OMA.R_oeis_a091508_R2_H1_R1
open OMA.S_oeis_a091508 Finset

/-- There is a value seen arbitrarily late after the trajectory first
visits the diagonal or the region below it. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → (∃ j : ℕ, b n j ≤ j+1) →
    ∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, ∃ i ≥ N, b n i = C

/-- Each value that recurs infinitely often has positive upper Banach
density. The tested intervals can begin anywhere. -/
def H2 : Prop :=
  ∀ n C : ℕ, 0 < n → (∀ N : ℕ, ∃ i ≥ N, b n i = C) →
    ∃ K : ℕ, 0 < K ∧ ∀ L : ℕ, ∃ J N : ℕ, L ≤ N ∧
      N ≤ K * ((Ico J (J+N)).filter (fun i => b n i = C)).card

variable {n j k h C A B D : ℕ}

lemma positive (hn : 0 < n) (i : ℕ) : 0 < b n i := by
  induction i with
  | zero => exact hn
  | succ i ih =>
    have gp : 0 < Nat.gcd (i+2) (b n i) := Nat.gcd_pos_of_pos_left _ (by omega)
    rw [b]
    split
    · omega
    exact Nat.div_pos (Nat.le_of_dvd ih (Nat.gcd_dvd_right _ _)) gp

lemma div_step (n j : ℕ) (g : Nat.gcd (j+2) (b n j) ≠ 1) :
    b n j = Nat.gcd (j+2) (b n j)*b n (j+1) := by
  rw [b,if_neg g]
  exact (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm

lemma smaller_div (hn : 0 < n) (g : Nat.gcd (j+2) (b n j) ≠ 1) :
    b n (j+1) < b n j := by
  have gp : 0 < Nat.gcd (j+2) (b n j) := Nat.gcd_pos_of_pos_left _ (by omega)
  rw [b,if_neg g]
  exact Nat.div_lt_self (positive hn j) (by omega)

lemma reduced_numerator {x y r : ℕ} (xp : 0 < x) (hx : y ∣ r*x) :
    y / Nat.gcd x y ∣ r := by
  let d := Nat.gcd x y
  have dp : 0 < d := Nat.gcd_pos_of_pos_left _ xp
  have dx : d ∣ x := Nat.gcd_dvd_left _ _
  have dy : d ∣ y := Nat.gcd_dvd_right _ _
  have co : (y/d).Coprime (x/d) := (Nat.coprime_div_gcd_div_gcd dp).symm
  apply co.dvd_of_dvd_mul_right
  apply (Nat.div_dvd_iff_dvd_mul dy dp).mpr
  rw [mul_left_comm,Nat.mul_div_cancel' dx]
  exact hx

lemma drop_at {r : ℕ} (rp : 0 < r) (lt : r < C)
    (cert : b n k ∣ r*(k+2)) :
    b n k < C ∨ b n (k+1) < C := by
  have z := Nat.le_of_dvd rp (reduced_numerator (by omega : 0 < k+2) cert)
  by_cases h : Nat.gcd (k+2) (b n k)=1
  · rw [h,Nat.div_one] at z
    exact .inl (z.trans_lt lt)
  right
  rw [b,if_neg h]
  exact z.trans_lt lt

/-- A single divisibility certificate implies a smaller value. Conversely
the first smaller value serves as its own certificate. -/
theorem descent_iff (hn : 0 < n) :
    (∃ i ≥ j, b n i < C) ↔
      ∃ k ≥ j, ∃ r : ℕ, 0 < r ∧ r < C ∧ b n k ∣ r*(k+2) := by
  constructor
  · rintro ⟨i,hi,lt⟩
    exact ⟨i,hi,_,positive hn i,lt,dvd_mul_right _ _⟩
  rintro ⟨i,hi,r,rp,lt,cert⟩
  rcases drop_at rp lt cert with a|a
  · exact ⟨i,hi,a⟩
  exact ⟨i+1,by omega,a⟩

lemma step_gcd_bound (C B A D x y : ℕ)
    (balance : D*y+B = A*x+C) (ne : B ≠ C) :
    Nat.gcd x y ≤ B+C := by
  have l : Nat.gcd x y ∣ D*y := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
  have r : Nat.gcd x y ∣ A*x := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
  rcases lt_or_gt_of_ne ne with h|h
  · have z := Nat.dvd_sub l r
    have := Nat.le_of_dvd (by omega : 0 < D*y - A*x) z
    omega
  have z := Nat.dvd_sub r l
  have := Nat.le_of_dvd (by omega : 0 < A*x - D*y) z
  omega

lemma add_size (hc : 2 ≤ C) (pd : 1 ≤ D) :
    (A+D)+(B+(A+D))+D+C ≤ (A+B+D+C)^2 := by
  have h : 3 ≤ A+B+D+C := by omega
  have u := Nat.mul_le_mul_right (A+B+D+C) h
  rw [pow_two]
  omega

lemma divide_size (hc : 2 ≤ C) (g : ℕ) (small : g ≤ B+C) :
    A+(B+A)+D*g+C ≤ (A+B+D+C)^2 := by
  have u := Nat.mul_le_mul_right (A+B+D+C) (show D+2 ≤ A+B+D+C by omega)
  rw [add_mul] at u
  have v := Nat.mul_le_mul_left D (show g ≤ A+B+D+C by omega)
  rw [pow_two]
  omega

/-- This uses the affine coordinates suggested by @vavo in #2810480.
The sum of their sizes is bounded by repeated squaring. -/
theorem carry (e : b n j=C) (base : 2 ≤ C)
    (clean : Nat.gcd (j+2) C=1)
    (no : ∀ i ≤ h, C ≤ b n (j+i)) :
    ∃ A B D : ℕ, 1 ≤ D ∧ A ≤ B ∧ (0 < h → 0 < A) ∧
      (B=0 → D=1) ∧ (A=B → A<C) ∧
      D*b n (j+h)+B=A*(j+h+2)+C ∧
      A+B+D+C ≤ (C+1)^(2^h) := by
  induction h with
  | zero =>
    refine ⟨0,0,1,by omega,le_rfl,by omega,by omega,by omega,?_,?_⟩
    · simp [e]
    simp [Nat.add_comm]
  | succ h ih =>
    obtain ⟨A,B,D,pd,ab,apos,b0,small,id,size⟩ := ih (fun i hi => no i (by omega))
    by_cases divided : Nat.gcd (j+h+2) (b n (j+h))=1
    · refine ⟨A+D,B+(A+D),D,pd,by omega,by omega,by omega,?_,?_,?_⟩
      · intro a
        have := b0 (by omega)
        omega
      · have next : b n (j+(h+1))=b n (j+h)+(j+h+2) := by
          rw [← Nat.add_assoc,b,if_pos divided]
        rw [next]
        linear_combination id
      · rw [pow_succ 2 h,pow_mul]
        exact (add_size base pd).trans (Nat.pow_le_pow_left size 2)
    have hp : 0 < h := by
      by_contra! empty
      have done : Nat.gcd (j+h+2) (b n (j+h))=1 := by
        simpa only [show h=0 by omega,Nat.add_zero,e] using clean
      exact divided done
    have a := apos hp
    have ne : B ≠ C := by
      intro bc
      have cert : b n (j+h) ∣ A*(j+h+2) := by
        have eq : A*(j+h+2)=D*b n (j+h) := by omega
        rw [eq]
        exact dvd_mul_left _ _
      have few : A<C := by omega
      have early := no h (by omega)
      have late := no (h+1) le_rfl
      rw [← Nat.add_assoc] at late
      rcases drop_at a few cert with d|d <;> omega
    let g := Nat.gcd (j+h+2) (b n (j+h))
    have pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
    have dv : b n (j+h) = g*b n (j+(h+1)) := by
      rw [← Nat.add_assoc j h 1]
      exact div_step n _ divided
    refine ⟨A,B+A,D*g,Nat.mul_pos pd pos,by omega,by omega,by omega,by omega,?_,?_⟩
    · rw [mul_assoc D g,← dv]
      linear_combination id
    · rw [pow_succ 2 h,pow_mul]
      have bound : g ≤ B+C := step_gcd_bound C B A D _ _ id ne
      exact (divide_size base g bound).trans (Nat.pow_le_pow_left size 2)

theorem short_rise (e : b n j=C) (base : 2 ≤ C) (clean : Nat.gcd (j+2) C=1)
    (hp : 0 < h) (no : ∀ i ≤ h, C ≤ b n (j+i))
    (late : C*(C+1)^(2^h) < j+h+2) :
    C < b n (j+h) := by
  obtain ⟨A,B,D,_,_,apos,_,_,id,size⟩ := carry e base clean no
  by_contra! le
  have d := Nat.mul_le_mul_left D le
  have sm := Nat.mul_le_mul_right C size
  have st := Nat.le_mul_of_pos_left (j+h+2) (apos hp)
  have b := Nat.le_mul_of_pos_right B (show 0<C by omega)
  nlinarith

lemma final_bound (e : b n j = A) (ha : 2 ≤ A) (c : A ≤ C) (hp : 0 < h) (hlen : h ≤ k)
    (no : ∀ i ≤ h, A ≤ b n (j+i)) (endp : b n (j+h) ≤ C) :
    j+h+2 ≤ C*(C+1)^(2^k) := by
  have clean : Nat.gcd (j+2) A = 1 := by
    by_contra bad
    have de : Nat.gcd (j+2) (b n j)≠1 := by rwa [e]
    have low := no 1 (by omega)
    have gp : 0 < Nat.gcd (j+2) (b n j) := Nat.gcd_pos_of_pos_left _ (by omega)
    have high := div_step n j de
    have hh := Nat.mul_le_mul_right (b n (j+1)) (by omega : 2 ≤ Nat.gcd (j+2) (b n j))
    omega
  obtain ⟨u,v,q,_,_,apos,_,_,eq,sz⟩ := carry e ha clean no
  have hi : (A+1)^(2^h) ≤ (C+1)^(2^k) :=
    (Nat.pow_le_pow_left (by omega : A+1 ≤ C+1) _).trans
      (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by decide) hlen))
  have b := Nat.mul_le_mul_right C (sz.trans hi)
  have t := Nat.le_mul_of_pos_left (j+h+2) (apos hp)
  have q1 := Nat.mul_le_mul_left q endp
  have v1 := Nat.le_mul_of_pos_right v (by omega : 0 < C)
  nlinarith

theorem record_before (jlt : j < k) (size : k ≤ j+h)
    (late : C*(C+1)^(2^h) < k+2) (small : b n k ≤ C)
    (no : ∀ i ∈ Icc j k, 2 ≤ b n i) :
    b n k < b n j := by
  by_contra! fail
  obtain ⟨i,mem,least⟩ := exists_min_image (Ico j k) (b n) (nonempty_Ico.mpr jlt)
  obtain ⟨ji,ik⟩ := mem_Ico.mp mem
  have low := (least j (mem_Ico.mpr ⟨le_rfl,jlt⟩)).trans fail
  have a := no i (mem_Icc.mpr ⟨ji,ik.le⟩)
  have endp : b n (i+(k-i)) ≤ C := by rwa [Nat.add_sub_of_le ik.le]
  have u := final_bound (j:=i) (n:=n) rfl a (low.trans small)
    (show 0 < k-i by omega) (show k-i ≤ h by omega) (by
      intro l hl
      rcases lt_or_eq_of_le (show i+l ≤ k by omega) with lt|eq
      · exact least _ (mem_Ico.mpr ⟨by omega,lt⟩)
      rwa [eq]) endp
  omega

lemma return_gap (jlt : j < k) (size : k ≤ j+h)
    (late : C*(C+1)^(2^h) < k+2)
    (small : b n k ≤ C) (flat : b n j ≤ b n k)
    (hn : 0 < n) : ∃ i ∈ Icc j k, b n i=1 := by
  by_contra! no
  refine flat.not_gt (record_before jlt size late small (fun i hi => ?_))
  have a := no i hi
  have p := positive hn i
  omega

lemma block_close {i J : ℕ} (pos : 0 < h) (ai : J ≤ i) (aj : J ≤ j)
    (same : (i-J)/h = (j-J)/h) : j ≤ i+h := by
  have a := Nat.mod_add_div (i-J) h
  have d := Nat.mod_add_div (j-J) h
  have c := Nat.mod_lt (j-J) pos
  rw [same] at a
  omega

lemma count_after (n J N C h : ℕ) (pos : 0 < h)
    (no : ∀ i ∈ Ico J (J+N), 2 ≤ b n i) :
    ((Ico J (J+N)).filter fun i => C*(C+1)^(2^h) ≤ i ∧ b n i ≤ C).card ≤
      (N/h+1)*(C-1) := by
  let S := (Ico J (J+N)).filter fun i => C*(C+1)^(2^h) ≤ i ∧ b n i ≤ C
  let f (i : ℕ) := ((i-J)/h,b n i)
  have distinct {i j : ℕ} (hi : i ∈ S) (hj : j ∈ S) (lt : i < j)
      (eq : f i=f j) : False := by
    obtain ⟨bi,_,_⟩ := mem_filter.mp hi
    obtain ⟨bj,late,small⟩ := mem_filter.mp hj
    obtain ⟨lo,_⟩ := mem_Ico.mp bi
    obtain ⟨lo',top⟩ := mem_Ico.mp bj
    have frac : (i-J)/h=(j-J)/h := congrArg Prod.fst eq
    have val : b n i=b n j := congrArg Prod.snd eq
    have z := record_before lt (block_close pos lo lo' frac) (by omega) small
      (fun k hk => no k (mem_Ico.mpr (by have := mem_Icc.mp hk;omega)))
    omega
  have inj : Set.InjOn f ↑S := by
    intro i hi j hj eq
    rcases lt_trichotomy i j with h|h|h
    · exact (distinct hi hj h eq).elim
    · exact h
    exact (distinct hj hi h eq.symm).elim
  have sub : S.image f ⊆ (range (N/h+1)) ×ˢ (Icc 2 C) := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    obtain ⟨bd,_,small⟩ := mem_filter.mp hi
    have a : (i-J)/h ≤ N/h := Nat.div_le_div_right (show i-J ≤ N by have := mem_Ico.mp bd;omega)
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le a),mem_Icc.mpr ⟨no i bd,small⟩⟩
  have size := card_le_card sub
  rw [card_image_iff.mpr inj,card_product,card_range,Nat.card_Icc,
    show C+1-2=C-1 by omega] at size
  exact size

theorem packing (n J N C h : ℕ) (pos : 0 < h)
    (no : ∀ i ∈ Ico J (J+N), 2 ≤ b n i) :
    ((Ico J (J+N)).filter fun i => b n i ≤ C).card ≤
      C*(C+1)^(2^h) + (N/h+1)*(C-1) := by
  let T := C*(C+1)^(2^h)
  have main := count_after n J N C h pos no
  have sub : ((Ico J (J+N)).filter fun i => b n i ≤ C) ⊆
      (range T) ∪ ((Ico J (J+N)).filter fun i => T ≤ i ∧ b n i ≤ C) := by
    intro i hi
    obtain ⟨e,hb⟩ := mem_filter.mp hi
    rcases lt_or_ge i T with a|a
    · exact mem_union_left _ (mem_range.mpr a)
    exact mem_union_right _ (mem_filter.mpr ⟨e,a,hb⟩)
  have bnd := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range] at bnd
  exact bnd.trans (Nat.add_le_add_left main _)

variable {J N K : ℕ}

lemma sparse_estimate (K C N X T h : ℕ)
    (bh : 2*K*(C-1)+1=h) (large : 2*K*(T+(C-1)) < N)
    (bound : X ≤ T+(N/h+1)*(C-1)) :
    K*X < N := by
  have a := Nat.mul_le_mul_right (N/h) (show 2*K*(C-1) ≤ h by omega)
  have b := Nat.mul_div_le N h
  have c := Nat.mul_le_mul_left (2*K) bound
  nlinarith

/-- Any interval of sufficiently large length, at any offset, has
arbitrarily small relative frequency of visits to a fixed finite set. -/
theorem rare (hn : 0 < n) (start : ℕ) (miss : ∀ j ≥ start, b n j ≠ 1)
    (C K : ℕ) :
    ∃ L, ∀ J ≥ start, ∀ N ≥ L,
      K * ((Ico J (J+N)).filter (fun i => b n i ≤ C)).card < N := by
  let h := 2*K*(C-1)+1
  let T := C*(C+1)^(2^h)
  refine ⟨2*K*(T+(C-1))+1,?_⟩
  intro J lo N size
  have two (i : ℕ) (hi : i ∈ Ico J (J+N)) : 2 ≤ b n i := by
    have ne := miss i (lo.trans (mem_Ico.mp hi).1)
    have pos := positive hn i
    omega
  exact sparse_estimate K C N _ T h rfl size
    (packing n J N C h (by unfold h;omega) two)

lemma next_hit (one : b n j = 1) :
    b n (j+1)=j+3 ∧ b n (j+2)=1 := by
  have next : b n (j+1)=j+3 := by rw [b,one];simp;omega
  refine ⟨next,?_⟩
  rw [show j+2=j+1+1 by omega,b,next,show j+1+2=j+3 by omega]
  simp only [Nat.gcd_self,if_neg (show j+3 ≠ 1 by omega),Nat.div_self (by omega : 0 < j+3)]

lemma even_returns (one : b n j=1) (q : ℕ) : b n (j+2*q) = 1 := by
  induction q with
  | zero => simpa using one
  | succ q ih =>
    rw [show j+2*(q+1)=j+2*q+2 by omega]
    exact (next_hit ih).2

lemma regular (one : b n j = 1) (late : j ≤ k) :
    b n k = 1 ∨ b n k=k+2 ∧ b n (k+1)=1 := by
  induction k,late using Nat.le_induction with
  | base => exact Or.inl one
  | succ k _ ih =>
    rcases ih with hit|⟨_,hit⟩
    · exact Or.inr (next_hit hit)
    exact Or.inl hit

lemma count_le (n C J N : ℕ) :
    ((Ico J (J+N)).filter fun i => b n i ≤ C).card ≤ N := by
  have a := card_le_card (filter_subset (fun i => b n i ≤ C) (Ico J (J+N)))
  rwa [Nat.card_Ico,Nat.add_sub_cancel_left] at a

lemma last_point (n C J N : ℕ) :
    ((Ico J (J+(N+1))).filter fun i => b n i ≤ C).card =
      ((Ico J (J+N)).filter fun i => b n i ≤ C).card + if b n (J+N) ≤ C then 1 else 0 := by
  have e : insert (J+N) (Ico J (J+N)) = Ico J (J+(N+1)) := by
    rw [← Nat.add_assoc]
    exact insert_Ico_right_eq_Ico_succ (by omega)
  rw [← e,filter_insert]
  split_ifs
  · rw [card_insert_of_notMem]
    simp
  omega

lemma pair_count (one : b n j = 1) (pos : 1 ≤ C) {J N : ℕ}
    (a : j ≤ J+N) (c : C ≤ J+N) :
    ((Ico J (J+(N+2))).filter fun i => b n i ≤ C).card =
      ((Ico J (J+N)).filter fun i => b n i ≤ C).card + 1 := by
  rw [last_point n C J (N+1), last_point n C J N,← Nat.add_assoc J N 1]
  rcases regular one a with hit|⟨big,hit⟩
  · have high := (next_hit hit).1
    rw [if_pos (hit.trans_le pos),if_neg (by omega)]
  · rw [if_neg (by omega),if_pos (hit.trans_le pos)]

/-- After any hit of one, twice the number of visits to [1,C] differs
from the length of a window by at most j+C+1, uniformly over its start. -/
theorem half (one : b n j=1) (pos : 1 ≤ C) (J N : ℕ) :
    let count := ((Ico J (J+N)).filter fun i => b n i ≤ C).card
    N ≤ 2*count+(j+C+1) ∧ 2*count ≤ N+(j+C+1) := by
  dsimp only
  induction N using Nat.twoStepInduction with
  | zero => simp
  | one => have := count_le n C J 1;omega
  | more N ih _ =>
    by_cases bound : j ≤ J+N ∧ C ≤ J+N
    · rw [pair_count one pos bound.1 bound.2]
      omega
    have := count_le n C J (N+2)
    omega

theorem positive_windows (hn : 0 < n) {start : ℕ} (pos : 1 ≤ C) :
    (∃ k ≥ start, b n k=1) ↔
      ∃ K : ℕ, ∀ L : ℕ, ∃ J ≥ start, ∃ N ≥ L,
        N ≤ K * ((Ico J (J+N)).filter fun i => b n i ≤ C).card := by
  constructor
  · rintro ⟨i,lo,one⟩
    refine ⟨2,fun L => ⟨i+C,by omega,2*L,by omega,?_⟩⟩
    induction L with
    | zero => omega
    | succ L ih =>
      rw [Nat.mul_succ,pair_count one pos (by omega) (by omega)]
      omega
  rintro ⟨K,h⟩
  by_contra! miss
  obtain ⟨M,cap⟩ := rare hn start miss C K
  obtain ⟨J,hJ,N,hN,e⟩ := h M
  exact (cap J hJ N hN).not_ge e

/-- Both new questions are necessary as well. In particular this checks
that the density hypothesis does not demand a stronger conclusion. -/
theorem necessary (done : OMA.R_oeis_a091508_R2.H1) : H1 ∧ H2 := by
  constructor
  · rintro n hn ⟨j,lo⟩
    obtain ⟨k,_,one⟩ := done n j hn lo
    exact ⟨1,by decide,fun N => ⟨k+2*N,by omega,even_returns one N⟩⟩
  intro n C hn recurs
  obtain ⟨i,ci,at_i⟩ := recurs C
  obtain ⟨j,_,one⟩ := done n i hn (by omega)
  obtain ⟨k,hi,at_k⟩ := recurs (j+C+1)
  have first : C=1 := by
    rcases regular one (by omega : j ≤ k) with a|a <;> omega
  rw [first]
  refine ⟨2,by decide,?_⟩
  intro L
  let f (r : ℕ) := j+2*r
  let S := (Ico j (j+2*L)).filter fun i => b n i=1
  have sub : (range L).image f ⊆ S := by
    intro i e
    obtain ⟨r,hr,rfl⟩ := mem_image.mp e
    have rL := mem_range.mp hr
    exact mem_filter.mpr ⟨mem_Ico.mpr (by unfold f;omega),even_returns one r⟩
  have bound := card_le_card sub
  have inj : Function.Injective f := by intro a d;unfold f;omega
  rw [card_image_of_injective _ inj,card_range] at bound
  exact ⟨j,2*L,by omega,Nat.mul_le_mul_left _ bound⟩

theorem main : H1 → H2 → OMA.R_oeis_a091508_R2.H1 := by
  intro recurrent density n j hn low
  obtain ⟨C,positiveC,returns⟩ := recurrent n hn ⟨j,low⟩
  obtain ⟨K,_,many⟩ := density n C hn returns
  have found : ∃ k ≥ 0, b n k=1 := by
    apply (positive_windows hn positiveC).mpr
    refine ⟨K,fun L => ?_⟩
    obtain ⟨J,N,size,bound⟩ := many L
    refine ⟨J,Nat.zero_le _,N,size,bound.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
    intro i hi
    obtain ⟨mem,eq⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem,eq.le⟩
  obtain ⟨k,_,one⟩ := found
  exact ⟨k+2*j,by omega,even_returns one j⟩

end OMA.R_oeis_a091508_R2_H1_R1
