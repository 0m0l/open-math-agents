import OMAReductions.R_mo_271115_R1
import Mathlib

/-!
# Diameter bound via three moves to a transversal

Step mo-271115.R1.H2. Credit: @Aranduil.

For the rotation by conjugation and padding by equal colors, see
M. van de Vel, arXiv:1701.02325, section 4, especially Theorem 4.5.
We prove a bound of 11(n+2) single moves for every n ≥ 2,
independent of the six-move routing hypothesis. Here a third move is allowed in reaching a transversal. We use the
first four factorial moments and then pack the columns greedily.
-/

namespace Torus
open OMA.S_mo_271115 Finset Equiv Fin.NatCast
open scoped Classical
noncomputable section

variable {n : ℕ} [NeZero n]

/-! ## Occupancy after parallel shifts -/

abbrev Family (n : ℕ) := Fin n → Finset (Fin n)

def line (B : Family n) (s : Finset (Fin n)) (v : Shifts n) (r : Fin n) : Finset (Fin n) :=
  s.filter fun i => r-v i ∈ B i

def mass (B : Family n) (s : Finset (Fin n)) : ℤ := ∑ i ∈ s, ((B i).card : ℤ)

def moment (B : Family n) (s : Finset (Fin n)) (p : ℤ → ℤ) : ℤ :=
  ∑ v : Shifts n, ∑ r, p (line B s v r).card

def choices (n : ℕ) : ℤ := Fintype.card (Shifts n)

private theorem sum_test (A : Finset (Fin n)) (a k : Fin n) (x : ℤ) :
    (∑ z, if a-(k+z) ∈ A then x else 0) = (A.card : ℤ)*x := by
  have h : (∑ z, if a-(k+z) ∈ A then x else 0) = ∑ z, if z ∈ A then x else 0 :=
    Fintype.sum_equiv ((Equiv.addLeft k).trans (Equiv.subLeft a)) _ _ (by intro; rfl)
  rw [h,← Finset.sum_filter]
  simp

theorem line_mass (B : Family n) (s : Finset (Fin n)) (v : Shifts n) :
    (∑ r, ((line B s v r).card : ℤ)) = mass B s := by
  simp only [line,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  have h := Fintype.sum_equiv (Equiv.subRight (v i))
    (fun r => if r-v i ∈ B i then (1 : ℤ) else 0)
    (fun r => if r ∈ B i then (1 : ℤ) else 0) (by intro; rfl)
  rw [h,← Finset.sum_filter]
  simp

private lemma first (B : Family n) (s : Finset (Fin n)) :
    moment B s id = choices n * mass B s := by
  simp only [moment,id_eq,line_mass,sum_const,card_univ,nsmul_eq_mul,choices]

-- Average a function of the load before inserting i. The shift at i
-- can be varied freely without changing that load.
private lemma average (B : Family n) (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s)
    (q : ℤ → ℤ) :
    (n : ℤ) * (∑ v : Shifts n, ∑ r, if r-v i ∈ B i then q (line B s v r).card else 0) =
    (B i).card * moment B s q := by
  let A (z : Fin n) (v : Shifts n) (r : Fin n) : ℤ :=
    if r-(v i+z) ∈ B i then q (line B s v r).card else 0
  have ht (z : Fin n) :
      (∑ v, ∑ r, A z v r) =
      ∑ v : Shifts n, ∑ r, if r-v i ∈ B i then q (line B s v r).card else 0 := by
    apply Fintype.sum_equiv (Equiv.addRight (Pi.single i z))
    intro v
    refine sum_congr rfl ?_
    intro r _
    have eq : line B s (v + Pi.single i z) r = line B s v r := by
      apply filter_congr
      intro j hj
      simp [Pi.single_eq_of_ne (ne_of_mem_of_not_mem hj hi)]
    change A z v r = if r-(v + Pi.single i z : Shifts n) i ∈ B i then
      q (line B s (v + Pi.single i z) r).card else 0
    rw [eq]
    simp [A]
  have aux := sum_congr (s₁ := univ) rfl (fun z _ => ht z)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at aux
  rw [← aux,sum_comm]
  unfold moment
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro v _
  rw [sum_comm,Finset.mul_sum]
  exact sum_congr rfl (fun r _ => sum_test _ _ _ _)

private lemma next_moment (B : Family n) (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s)
    (p q : ℤ → ℤ) (b : ℤ) (diff : ∀ x, p (x+1) = p x + b*q x) :
    (n : ℤ)*moment B (insert i s) p = n*moment B s p + b*(B i).card*moment B s q := by
  have step (v : Shifts n) (r : Fin n) :
      p (line B (insert i s) v r).card = p (line B s v r).card +
      b*(if r-v i ∈ B i then q (line B s v r).card else 0) := by
    have hn : i ∉ line B s v r := fun h => hi (mem_filter.mp h).1
    unfold line at *
    rw [filter_insert]
    split
    · rw [card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one,diff]
    · simp
  conv => lhs; rhs; unfold moment
  simp_rw [step,sum_add_distrib,← Finset.mul_sum]
  have h := average B s i hi q
  unfold moment at *
  linear_combination b*h

def falling2 (x : ℤ) := x*(x-1)
def falling3 (x : ℤ) := x*(x-1)*(x-2)
def falling4 (x : ℤ) := x*(x-1)*(x-2)*(x-3)

-- Algebra of the factorial moment recursion. In the last inequality
-- the slack increases by exactly 2*k^3*V.
private lemma moments_step (N T k V A B C X Y Z : ℤ) (hn : 0 < N) (ht : 0 ≤ T)
    (hk : 0 ≤ k) (hv : 0 ≤ V) (ha : 0 ≤ A)
    (x : N*X = N*A + 2*k*(V*T)) (y : N*Y = N*B + 3*k*A)
    (z : N*Z = N*C + 4*k*B) (a : N*A ≤ T^2*V)
    (b : N*B ≤ T*A) (c : N*C ≤ T*B)
    (d : 3*T*N*A ≤ N^2*B + 2*T^3*V) :
    N*X ≤ (k+T)^2*V ∧ N*Y ≤ (k+T)*X ∧ N*Z ≤ (k+T)*Y ∧
    3*(k+T)*N*X ≤ N^2*Y + 2*(k+T)^3*V := by
  refine ⟨?_,?_,?_,?_⟩
  · have w : 0 ≤ k^2*V := by positivity
    linear_combination x + a + w
  · apply le_of_mul_le_mul_left _ hn
    have w : 0 ≤ 2*k^2*T*V := by positivity
    linear_combination N*y + N*b + 2*k*a - (k+T)*x + w
  · apply le_of_mul_le_mul_left _ hn
    have w : 0 ≤ 3*k^2*A := by positivity
    linear_combination N*z + N*c + 3*k*b - (k+T)*y + w
  · have w : 0 ≤ 2*k^3*V := by positivity
    linear_combination 3*(k+T)*x - N*y + d + w

omit [NeZero n] in
private lemma mass_nonneg (B : Family n) (s : Finset (Fin n)) : 0 ≤ mass B s :=
  sum_nonneg fun _ _ => by positivity

private lemma falling_nonneg (k : ℕ) : 0 ≤ falling2 k := by
  unfold falling2
  by_cases h : k = 0
  · simp [h]
  · exact mul_nonneg (by positivity) (by omega)

private lemma choice_pos : 0 < choices n := by
  unfold choices
  exact_mod_cast Fintype.card_pos (α := Shifts n)

set_option maxHeartbeats 800000 in
theorem factorial_moments (B : Family n) (s : Finset (Fin n)) :
    let A := moment B s falling2
    let D := moment B s falling3
    let C := moment B s falling4
    let T := mass B s
    (n : ℤ)*A ≤ T^2*choices n ∧ (n : ℤ)*D ≤ T*A ∧ (n : ℤ)*C ≤ T*D ∧
      3*T*n*A ≤ (n : ℤ)^2*D + 2*T^3*choices n := by
  induction s using Finset.induction_on with
  | empty =>
    simp [moment,mass,line,falling2,falling3,falling4]
  | @insert i s hi ih =>
    have m : mass B (insert i s) = (B i).card + mass B s := sum_insert hi
    have x := next_moment B s i hi falling2 id 2 (by intro; unfold falling2; simp; ring)
    rw [first] at x
    have y := next_moment B s i hi falling3 falling2 3 (by intro; unfold falling3 falling2; ring)
    have z := next_moment B s i hi falling4 falling3 4 (by intro; unfold falling4 falling3; ring)
    rw [m]
    exact moments_step _ _ _ _ _ _ _ _ _ _ (by exact_mod_cast NeZero.pos n)
      (mass_nonneg B s) (by positivity) (choice_pos (n := n)).le
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => falling_nonneg _)
      x y z ih.1 ih.2.1 ih.2.2.1 ih.2.2.2

private lemma singleton_bound (k : ℕ) :
    6*(k : ℤ) - 6*falling2 k + 3*falling3 k - falling4 k ≤
      6 * (if k = 1 then (1 : ℤ) else 0) := by
  unfold falling2 falling3 falling4
  by_cases h : k ≤ 3
  · interval_cases k <;> decide
  · rw [if_neg (by omega : k ≠ 1)]
    have a : 0 ≤ (k : ℤ)-4 := by omega
    have b : 0 ≤ (k : ℤ)-3 := by omega
    have c : 0 ≤ (k : ℤ)-2 := by omega
    have w : 0 ≤ (k:ℤ)*(k-2)*(k-3)*(k-4) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) c) b) a
    linear_combination w

def singles (B : Family n) (s : Finset (Fin n)) (v : Shifts n) : Finset (Fin n) :=
  univ.filter fun r => (line B s v r).card = 1

def collisions (C : Family n) : ℤ := ∑ r, falling2 (C r).card

omit [NeZero n] in
private lemma aggregate (B : Family n) (s : Finset (Fin n)) :
    6*moment B s id - 6*moment B s falling2 + 3*moment B s falling3 -
      moment B s falling4 ≤ 6*∑ v, ((singles B s v).card : ℤ) := by
  simp only [moment,id_eq,singles,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    Finset.mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_le_sum (fun _ _ => sum_le_sum fun _ _ => singleton_bound _)

-- At least one third of the marks can be made singletons.
theorem many_singletons (B : Family n) (h : mass B univ = n) :
    ∃ v : Shifts n, n ≤ 3*(singles B univ v).card := by
  have hn : (0 : ℤ) < n := by exact_mod_cast NeZero.pos n
  obtain ⟨-,-,h₄,h₃⟩ := factorial_moments B univ
  rw [h] at h₃ h₄
  have low : 3*moment B univ falling2 ≤ moment B univ falling3 + 2*n*choices n := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn)
    linear_combination h₃
  have hi := le_of_mul_le_mul_left h₄ hn
  have sum := aggregate B univ
  rw [first,h] at sum
  have p : (∑ _v : Shifts n, (n : ℤ)) ≤ ∑ v : Shifts n, 3*((singles B univ v).card : ℤ) := by
    rw [sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum]
    unfold choices at *
    linarith only [sum,low,hi]
  obtain ⟨v,_,hv⟩ := exists_le_of_sum_le univ_nonempty p
  exact ⟨v,by exact_mod_cast hv⟩

-- Ordered collisions include both orders of each colliding pair.
theorem few_collisions (B : Family n) (s : Finset (Fin n)) (h : 3*mass B s ≤ 2*n) :
    ∃ v : Shifts n, 9*collisions (line B s v) ≤ 4*n := by
  have hn : (0 : ℤ) < n := by exact_mod_cast NeZero.pos n
  have sq : 9*(mass B s)^2 ≤ 4*(n : ℤ)^2 := by
    have hn' := mass_nonneg B s
    have e := pow_le_pow_left₀ (show 0 ≤ 3*mass B s by positivity) h 2
    linarith only [e]
  have hi := (factorial_moments B s).1
  have sum : (∑ v : Shifts n, 9*collisions (line B s v)) ≤ ∑ _v : Shifts n, (4 : ℤ)*n := by
    rw [← Finset.mul_sum,sum_const,card_univ,nsmul_eq_mul]
    change 9*moment B s falling2 ≤ choices n * (4*n)
    apply le_of_mul_le_mul_left _ hn
    have hv := choice_pos (n := n)
    linear_combination 9*hi + choices n*sq
  obtain ⟨v,_,hv⟩ := exists_le_of_sum_le univ_nonempty sum
  exact ⟨v,hv⟩

/-! ## Put back one-point rows -/

omit [NeZero n] in
lemma mass_mono (B : Family n) {s t : Finset (Fin n)} (e : s ⊆ t) : mass B s ≤ mass B t :=
  sum_le_sum_of_subset_of_nonneg e (fun _ _ _ => by positivity)

lemma put_back (B : Family n) (s : Finset (Fin n)) (v : Shifts n)
    (i : Fin n) (hi : i ∉ s) (h : (B i).card = 1) (hn : mass B s < n) :
    ∃ w, collisions (line B (insert i s) w) = collisions (line B s v) := by
  have ex : ∃ r, line B s v r = ∅ := by
    by_contra! hf
    have lb : (∑ _ : Fin n, (1 : ℤ)) ≤ ∑ r, ((line B s v r).card : ℤ) := by
      apply sum_le_sum
      intro r _
      have pos := card_pos.mpr (hf r)
      omega
    rw [line_mass] at lb
    simp at lb
    omega
  obtain ⟨r,hr⟩ := ex
  obtain ⟨a,ha⟩ := card_eq_one.mp h
  let w := Function.update v i (r-a)
  have eq (j : Fin n) : line B s w j = line B s v j := by
    apply filter_congr
    intro k hk
    rw [show w k = v k from Function.update_of_ne (ne_of_mem_of_not_mem hk hi) ..]
  have iff (j : Fin n) : j-w i ∈ B i ↔ j = r := by
    rw [ha,mem_singleton,show w i = r-a from Function.update_self ..]
    exact ⟨fun e => by rw [sub_eq_iff_eq_add.mp e]; abel, fun e => by rw [e]; abel⟩
  refine ⟨w, sum_congr rfl ?_⟩
  intro j _
  have step : line B (insert i s) w j =
      if j = r then insert i (line B s v j) else line B s v j := by
    rw [← eq j]
    simp only [line,filter_insert,iff j]
  rw [step]
  by_cases e : j = r
  · simp [e,hr,falling2]
  · simp [e]

lemma reinsert (B : Family n) (s t : Finset (Fin n)) (ht : ∀ i ∈ t, (B i).card = 1)
    (hn : mass B (s ∪ t) ≤ n) (v : Shifts n) :
    ∃ w, collisions (line B (s ∪ t) w) = collisions (line B s v) := by
  induction t using Finset.induction_on with
  | empty => exact ⟨v,by simp⟩
  | @insert i t hi ih =>
    rw [union_insert] at hn ⊢
    obtain ⟨u,hu⟩ := ih (fun j hj => ht j (mem_insert_of_mem hj))
      ((mass_mono B (subset_insert _ _)).trans hn)
    by_cases hit : i ∈ s ∪ t
    · rw [insert_eq_of_mem hit]
      exact ⟨u,hu⟩
    have one := ht i (mem_insert_self _ _)
    have m : mass B (insert i (s ∪ t)) = 1 + mass B (s ∪ t) := by
      unfold mass
      rw [sum_insert hit,one,Nat.cast_one]
    obtain ⟨w,hw⟩ := put_back B _ u i hit one (by omega)
    exact ⟨w,hw.trans hu⟩

theorem thin_after_shifting (B : Family n) (hn : mass B univ = n)
    (single : n ≤ 3*(univ.filter (fun i => (B i).card = 1)).card) :
    ∃ v : Shifts n, 9*collisions (line B univ v) ≤ 4*n := by
  let t := univ.filter (fun i => (B i).card = 1)
  let s := univ \ t
  have st : s ∪ t = univ := sdiff_union_of_subset (subset_univ _)
  have ht (i) (hi : i ∈ t) := (mem_filter.mp hi).2
  have m : mass B s + t.card = n := by
    have ms : mass B t = t.card := by
      calc
        _ = ∑ _i ∈ t, (1 : ℤ) := sum_congr rfl fun i hi => by rw [ht _ hi,Nat.cast_one]
        _ = _ := by simp
    have e : mass B (s ∪ t) = mass B s + mass B t := sum_union sdiff_disjoint
    rw [← ms,← e,st,hn]
  change n ≤ 3*t.card at single
  obtain ⟨v,hv⟩ := few_collisions B s (by omega)
  obtain ⟨w,hw⟩ := reinsert B s t ht (by rw [st,hn]) v
  rw [st] at hw
  exact ⟨w,hw ▸ hv⟩

/-! ## Pack the last columns in decreasing order of size -/

def placed (B : Family n) (s : Finset (Fin n)) (v : Shifts n) :=
  s.biUnion fun i => (B i).image (fun a => a+v i)

def separated (B : Family n) (s : Finset (Fin n)) (v : Shifts n) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, ∀ a ∈ B i, ∀ b ∈ B j, a+v i = b+v j → i = j

omit [NeZero n] in
private lemma pack_room (B : Family n) (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s)
    (small : ∀ j ∈ s, (B i).card ≤ (B j).card)
    (total : mass B univ = n) (few : 9*collisions B ≤ 4*n)
    (n0 : 0 < n) : mass B s * (B i).card < n := by
  let k : ℤ := (B i).card
  change mass B s * k < n
  have l : k + mass B s ≤ n := by
    have h := mass_mono B (subset_univ (insert i s))
    rw [total] at h
    rwa [show k + mass B s = mass B (insert i s) by unfold mass k; rw [sum_insert hi]]
  by_cases e : k ≤ 1
  · have hk : 0 ≤ k := by unfold k; positivity
    rcases show k = 0 ∨ k = 1 by omega with rfl'|rfl' <;> rw [rfl'] <;> linarith
  have cost : mass B s * k ≤ 2*collisions B := by
    calc
      mass B s * k ≤ 2 * ∑ j ∈ s, falling2 (B j).card := by
        unfold mass
        rw [Finset.sum_mul,Finset.mul_sum]
        apply sum_le_sum
        intro j hj
        have hn : k ≤ (B j).card := by unfold k; exact_mod_cast small j hj
        have hk : k ≤ 2*((B j).card : ℤ) - 2 := by omega
        unfold falling2
        nlinarith [mul_le_mul_of_nonneg_left hk (Int.natCast_nonneg (B j).card)]
      _ ≤ 2*collisions B := mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => falling_nonneg _)) (by decide)
  omega

-- Adapted from the parent reduction's place_heavy by @Deldor14.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0c39bc7b8368f5963fc1b02ee18abc40f949d177/reductions/mo-271115.R1.lean
-- In this translate argument a forbidden
-- shift is a difference between a previously occupied row and a new row.
private lemma insert_packed (B : Family n) (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s)
    (v : Shifts n) (hv : separated B s v) (room : mass B s * (B i).card < n) :
    ∃ w, separated B (insert i s) w := by
  let old := placed B s v
  let bad := (old ×ˢ B i).image (fun p => p.1-p.2)
  have cap : (old.card : ℤ) ≤ mass B s := by
    unfold mass
    have a : old.card ≤ ∑ j ∈ s, (B j).card :=
      card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
    exact_mod_cast a
  have space : bad.card < (univ : Finset (Fin n)).card := by
    refine card_image_le.trans_lt ?_
    rw [card_product,card_univ,Fintype.card_fin]
    exact_mod_cast (mul_le_mul_of_nonneg_right cap
      (Int.natCast_nonneg (B i).card)).trans_lt room
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card space
  let w := Function.update v i z
  have wi : w i = z := Function.update_self ..
  have wj {j} (hj : j ∈ s) : w j = v j :=
    Function.update_of_ne (ne_of_mem_of_not_mem hj hi) ..
  have sep {j a b} (hj : j ∈ s) (ha : a ∈ B i) (hb : b ∈ B j) :
      a+z ≠ b+v j := by
    intro h
    apply hz
    exact mem_image.mpr ⟨(b+v j,a),mem_product.mpr
      ⟨mem_biUnion.mpr ⟨j,hj,mem_image.mpr ⟨b,hb,rfl⟩⟩,ha⟩,
      by dsimp; rw [← h]; abel⟩
  refine ⟨w,?_⟩
  intro j h₁ k h₂ a ha b hb he
  rcases mem_insert.mp h₁ with rfl|hj <;> rcases mem_insert.mp h₂ with rfl|hk
  · rfl
  · rw [wi,wj hk] at he
    exact (sep hk ha hb he).elim
  · rw [wi,wj hj] at he
    exact (sep hj hb ha he.symm).elim
  · rw [wj hj,wj hk] at he
    exact hv _ hj _ hk _ ha _ hb he

theorem pack (B : Family n) (total : mass B univ = n)
    (few : 9*collisions B ≤ 4*n) (s : Finset (Fin n)) : ∃ v, separated B s v := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · subst s
      exact ⟨0,by simp [separated]⟩
    obtain ⟨i,hi,hl⟩ := exists_min_image s (fun i => (B i).card) h
    obtain ⟨v,hv⟩ := ih _ (erase_ssubset hi)
    have room := pack_room B (s.erase i) i (notMem_erase _ _)
      (fun j hj => hl j (mem_of_mem_erase hj)) total few (NeZero.pos _)
    simpa only [insert_erase hi] using insert_packed B (s.erase i) i (notMem_erase _ _) v hv room

/-! ## Ordered routing to row zero -/

def columns (S : Finset (Cell n)) : Family n :=
  fun c => univ.filter (fun r => (r,c) ∈ S)

omit [NeZero n] in
lemma columns_total (S : Finset (Cell n)) : mass (columns S) univ = S.card := by
  have e : S = univ.filter (fun p : Cell n => p ∈ S) := by ext; simp
  conv => rhs; rw [e,card_filter,Fintype.sum_prod_type]
  unfold mass columns
  simp only [card_filter,Nat.cast_sum]
  rw [sum_comm]

lemma move_total (B : Family n) (v : Shifts n) :
    mass (line B univ v) univ = mass B univ := line_mass B univ v

theorem route_three (p : Fin n → Cell n) (hp : Function.Injective p) :
    ∃ u h v : Shifts n, Function.Injective
      (fun i => (shiftColumns v (shiftRows h (shiftColumns u (p i)))).1) := by
  let S := univ.image p
  let B := columns S
  have hb : mass B univ = n := by
    rw [show B = columns S from rfl,columns_total]
    simp [S,card_image_of_injective _ hp]
  obtain ⟨u,hu⟩ := many_singletons B hb
  let C := line B univ u
  have hc : mass C univ = n := (move_total B _).trans hb
  obtain ⟨h,hh⟩ := thin_after_shifting C hc hu
  let D := line C univ h
  have hd : mass D univ = n := (move_total C _).trans hc
  obtain ⟨v,hv⟩ := pack D hd hh univ
  let a (i : Fin n) := (p i).1 + u (p i).2
  let b (i : Fin n) := (p i).2 + h (a i)
  have marked (i : Fin n) : (p i).1 ∈ B (p i).2 :=
    mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨i,mem_univ _,by simp⟩⟩
  have mid (i : Fin n) : (p i).2 ∈ C (a i) :=
    mem_filter.mpr ⟨mem_univ _, by simpa [a] using marked i⟩
  have last (i : Fin n) : a i ∈ D (b i) :=
    mem_filter.mpr ⟨mem_univ _, by simpa [b] using mid i⟩
  refine ⟨u,h,v,?_⟩
  intro i j e
  change a i + v (b i) = a j + v (b j) at e
  have eb := hv _ (mem_univ _) _ (mem_univ _) _ (last i) _ (last j) e
  rw [eb] at e
  have ea := add_right_cancel e
  unfold b at eb
  rw [ea] at eb
  have e₂ := add_right_cancel eb
  unfold a at ea
  rw [e₂] at ea
  exact hp (Prod.ext (add_right_cancel ea) e₂)

abbrev Move (n : ℕ) := Shifts n ⊕ Shifts n

def run (moves : List (Move n)) (x : Cell n) : Cell n := moves.foldl advance x

theorem route_five (p : Fin n → Cell n) (hp : Function.Injective p) :
    ∃ m : List (Move n), m.length = 5 ∧ ∀ i, run m (p i) = (0,i) := by
  obtain ⟨u,h,v,hv⟩ := route_three p hp
  let t (i : Fin n) := shiftColumns v (shiftRows h (shiftColumns u (p i)))
  let r (i : Fin n) := (t i).1
  let e := Equiv.ofBijective r (Finite.injective_iff_bijective.mp hv)
  let k (x : Fin n) := e.symm x - (t (e.symm x)).2
  let w (i : Fin n) := -r i
  refine ⟨[.inr u,.inl h,.inr v,.inl k,.inr w],rfl,?_⟩
  intro i
  change shiftColumns w (shiftRows k (t i)) = (0,i)
  have he : e.symm (t i).1 = i := e.symm_apply_apply i
  have ek : (t i).2 + k (t i).1 = i := by unfold k; rw [he]; abel
  simp only [shiftColumns,shiftRows,ek,w,r,add_neg_cancel]

/-! ## Connecting cycles of a color-compatible permutation -/

open Equiv.Perm

section Orbits

variable {X K : Type} [Fintype X] [DecidableEq X]

-- Cutting at most one outgoing edge of each old orbit does not
-- disconnect any two of its points, even when the cuts are rewired.
lemma cut_once (f g : Perm X)
    (cut : ∀ a b, g a ≠ f a → g b ≠ f b → f.SameCycle a b → a = b)
    {x y : X} (h : f.SameCycle x y) : g.SameCycle x y := by
  have step (a : X) : g.SameCycle a (f a) := by
    by_cases e : g a = f a
    · rw [← e]
      exact SameCycle.rfl.apply_right
    have walk (k : ℕ) : g.SameCycle (f a) ((f^(k+1)) a) := by
      induction k with
      | zero => simpa using SameCycle.refl g (f a)
      | succ k ih =>
        rw [pow_succ',Perm.mul_apply]
        by_cases u : g ((f^(k+1)) a) = f ((f^(k+1)) a)
        · rw [← u]
          exact ih.apply_right
        have z : f.SameCycle a ((f^(k+1)) a) := ⟨((k+1 : ℕ) : ℤ),by rw [zpow_natCast]⟩
        rw [← cut a _ e u z]
    obtain ⟨m,hm,_,e'⟩ := SameCycle.exists_pow_eq f (SameCycle.refl f a)
    have endpt := walk (m-1)
    rw [Nat.sub_add_cancel hm,e'] at endpt
    exact endpt.symm
  obtain ⟨k,-,-,rfl⟩ := SameCycle.exists_pow_eq f h
  clear h
  induction k with
  | zero => simp only [pow_zero,Perm.one_apply]; exact SameCycle.rfl
  | succ k ih =>
    rw [pow_succ',Perm.mul_apply]
    exact ih.trans (step _)

omit [DecidableEq X] in
lemma compatible_exists [Fintype K] [DecidableEq K] (A B : X → K)
    (h : ∀ c, (univ.filter fun x => A x = c).card = (univ.filter fun x => B x = c).card) :
    ∃ f : Perm X, ∀ x, B (f x) = A x := by
  let E (c : K) := Fintype.equivOfCardEq (α := {x // A x = c}) (β := {x // B x = c})
    (by rw [Fintype.card_subtype,Fintype.card_subtype,h])
  let f := (Equiv.sigmaFiberEquiv A).symm.trans
    ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv B))
  exact ⟨f,fun x => (E (A x) ⟨x,rfl⟩).property⟩

lemma combine_colors (A B : X → K) (h : ∃ f : Perm X, ∀ x, B (f x) = A x) :
    ∃ f : Perm X, (∀ x, B (f x) = A x) ∧ ∀ x y, A x = A y → f.SameCycle x y := by
  let ok := univ.filter (fun f : Perm X => ∀ x, B (f x) = A x)
  let pairs (f : Perm X) := univ.filter (fun p : X × X => f.SameCycle p.1 p.2)
  obtain ⟨u,hu⟩ := h
  obtain ⟨f,hf,hm⟩ := exists_max_image ok (fun f => (pairs f).card)
    ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  have compat := (mem_filter.mp hf).2
  refine ⟨f,compat,?_⟩
  intro x y he
  by_contra hd
  let g := f * Equiv.swap x y
  have hg : g ∈ ok := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro a
    rw [show g a = f (Equiv.swap x y a) by rfl,compat]
    by_cases ha : a = x
    · rw [ha,swap_apply_left,he]
    by_cases hb : a = y
    · rw [hb,swap_apply_right,he]
    rw [swap_apply_of_ne_of_ne ha hb]
  have moved (a : X) (e : g a ≠ f a) : a = x ∨ a = y :=
    or_iff_not_imp_left.mpr fun hx => by
      by_contra hy
      exact e (congrArg f (swap_apply_of_ne_of_ne hx hy))
  have cut (a b : X) (ha : g a ≠ f a) (hb : g b ≠ f b) (e : f.SameCycle a b) : a = b := by
    rcases moved a ha with h₁|h₁ <;> rcases moved b hb with h₂|h₂ <;> subst a <;> subst b
    · rfl
    · exact (hd e).elim
    · exact (hd e.symm).elim
    · rfl
  have inc : pairs f ⊆ pairs g := fun _ e => mem_filter.mpr
    ⟨mem_univ _,cut_once f g cut (mem_filter.mp e).2⟩
  have xy : g.SameCycle x y := by
    have u' := cut_once f g cut (SameCycle.refl f y).apply_left
    rwa [← show g x = f y by simp [g],sameCycle_apply_left] at u'
  have strict : pairs f ⊂ pairs g := ⟨inc,fun r => hd (mem_filter.mp
    (r (show (x,y) ∈ pairs g from mem_filter.mpr ⟨mem_univ _,xy⟩))).2⟩
  exact (not_lt_of_ge (hm g hg)) (card_lt_card strict)

-- Pointwise connectivity is enough to transport an entire orbit.
lemma orbit_step (f g : Perm X) (e : ∀ x, g.SameCycle x (f x))
    {x y : X} (h : f.SameCycle x y) : g.SameCycle x y := by
  obtain ⟨k,-,-,rfl⟩ := SameCycle.exists_pow_eq f h
  clear h
  induction k with
  | zero => simp only [pow_zero,Perm.one_apply]; exact SameCycle.rfl
  | succ k ih =>
    rw [pow_succ',Perm.mul_apply]
    exact ih.trans (e _)

omit [DecidableEq X] in
lemma representatives (f : Perm X) :
    ∃ S : Finset X, (∀ x, ∃ y ∈ S, f.SameCycle x y) ∧
      ∀ x ∈ S, ∀ y ∈ S, f.SameCycle x y → x = y := by
  classical
  let Q : Setoid X := ⟨f.SameCycle,
    ⟨fun _ => SameCycle.rfl,fun h => h.symm,fun h k => h.trans k⟩⟩
  let p (x : X) := (Quotient.mk Q x).out
  have rel (x : X) : f.SameCycle (p x) x := Quotient.mk_out x
  refine ⟨univ.image p,fun x => ⟨p x,mem_image_of_mem _ (mem_univ _),(rel x).symm⟩,?_⟩
  intro x hx y hy
  obtain ⟨u,-,rfl⟩ := mem_image.mp hx
  obtain ⟨v,-,rfl⟩ := mem_image.mp hy
  intro e
  have eq : Quotient.mk Q u = Quotient.mk Q v :=
    Quotient.sound ((rel u).symm.trans (e.trans (rel v)))
  exact congrArg Quotient.out eq

lemma rotate_reps (S : Finset X) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    S.toList.formPerm.SameCycle x y := by
  by_cases h : x = y
  · subst y; exact SameCycle.rfl
  have e : 2 ≤ S.card := by
    have p : ({x,y} : Finset X) ⊆ S := by
      intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · exact hx
      · exact (mem_singleton.mp ha).symm ▸ hy
    simpa [h] using card_le_card p
  have supp : S.toList.formPerm.support = S := by
    rw [List.support_formPerm_of_nodup _ S.nodup_toList,Finset.toList_toFinset]
    intro z hz
    have he := congrArg List.length hz
    simp at he
    omega
  have cyc := List.isCycle_formPerm S.nodup_toList (by simpa using e)
  exact cyc.sameCycle (mem_support.mp (supp.symm ▸ hx)) (mem_support.mp (supp.symm ▸ hy))

lemma connect (f : Perm X) (S : Finset X)
    (cover : ∀ x, ∃ y ∈ S, f.SameCycle x y)
    (uniq : ∀ x ∈ S, ∀ y ∈ S, f.SameCycle x y → x = y) :
    ∀ x y, (f * S.toList.formPerm).SameCycle x y := by
  let r := S.toList.formPerm
  let g := f * r
  have changed (a) (e : g a ≠ f a) : a ∈ S := by
    by_contra h
    exact e (congrArg f (List.formPerm_apply_of_notMem (by simpa using h : a ∉ S.toList)))
  have included {a b} : f.SameCycle a b → g.SameCycle a b :=
    cut_once f g fun x y hx hy => uniq x (changed x hx) y (changed y hy)
  have linked (a) : g.SameCycle a (r a) := by
    have u := included (SameCycle.refl f (r a)).apply_left
    exact sameCycle_apply_left.mp (show g.SameCycle (g a) (r a) from u)
  intro x y
  obtain ⟨a,ha,hxa⟩ := cover x
  obtain ⟨b,hb,hyb⟩ := cover y
  exact (included hxa).trans
    ((orbit_step r g linked (rotate_reps S ha hb)).trans (included hyb.symm))

lemma full_list [Nontrivial X] (f : Perm X) (h : ∀ x y, f.SameCycle x y) :
    ∃ L : List X, L.Nodup ∧ L.length = Fintype.card X ∧ L.formPerm = f := by
  obtain ⟨x,y,hxy⟩ := exists_pair_ne X
  have hx : x ∈ f.support := by
    rw [mem_support]
    intro he
    obtain ⟨k,-,-,hk⟩ := SameCycle.exists_pow_eq f (h x y)
    have fix (i : ℕ) : (f^i) x = x := by
      induction i with
      | zero => rfl
      | succ i ih => rw [pow_succ',Perm.mul_apply,ih,he]
    exact hxy ((fix k).symm.trans hk)
  refine ⟨f.toList x,nodup_toList _ _,?_,?_⟩
  · have cover : (f.toList x).toFinset = univ := by
      ext a
      simp [mem_toList_iff,h,hx]
    rw [← List.toFinset_card_of_nodup (nodup_toList f x),cover,card_univ]
  · rw [formPerm_toList]
    exact Equiv.ext fun y => (h x y).cycleOf_apply

omit [Fintype X] in
lemma overlap (a b : List X) (z : X) :
    (a ++ z :: b).formPerm = (a ++ [z]).formPerm * (z :: b).formPerm := by
  induction a with
  | nil => simp
  | cons x a ih =>
    cases a with
    | nil => simp [List.formPerm_cons_cons]
    | cons y a =>
      simp only [List.cons_append,List.formPerm_cons_cons] at ih ⊢
      rw [ih,mul_assoc]

-- Lengthen the correcting cycle with extra cells of the color of
-- the successor of its last point. Only the action on colors matters.
omit [NeZero n] in
lemma pad_cycle [DecidableEq K] (A : X → K) (S : Finset X)
    (nonempty : S.Nonempty) (bound : S.card ≤ n)
    (balancedA : ∀ c, (univ.filter (fun x => A x = c)).card = n) :
    ∃ l : List X, l.Nodup ∧ l.length = n ∧ ∀ x, A (l.formPerm x) = A (S.toList.formPerm x) := by
  have hn : S.toList ≠ [] := by simpa using nonempty.ne_empty
  let z := S.toList.getLast hn
  let a := S.toList.dropLast
  have ha : S.toList = a ++ [z] := (List.dropLast_append_getLast hn).symm
  let R := S.toList.formPerm
  let fiber := univ.filter (fun x => A x = A (R z))
  have room : n-S.card ≤ (fiber \ S).card := by
    have hf : fiber.card = n := balancedA _
    have hh := card_le_card (show fiber ⊆ (fiber \ S) ∪ S from
      fun j hj => by
        by_cases e : j ∈ S
        · exact mem_union_right _ e
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hj,e⟩))
    have hu := card_union_le (fiber \ S) S
    omega
  obtain ⟨T,hT,len⟩ := le_card_iff_exists_subset_card.mp room
  have out {y} (hy : y ∈ T.toList) := mem_sdiff.mp (hT (mem_toList.mp hy))
  have dbl : (S.toList ++ T.toList).Nodup := by
    rw [List.nodup_append]
    exact ⟨S.nodup_toList,T.nodup_toList,fun _ hs _ ht e => (out ht).2 (e ▸ mem_toList.mp hs)⟩
  refine ⟨_,dbl,by rw [List.length_append,Finset.length_toList,Finset.length_toList,len]; omega,?_⟩
  intro x
  have nat : (S.toList ++ T.toList).formPerm = R * (z :: T.toList).formPerm := by
    unfold R
    rw [ha,List.append_assoc,List.singleton_append,overlap]
  rw [nat,Perm.mul_apply]
  have agree (y) (hy : y ∈ z :: T.toList) : A (R y) = A (R z) := by
    rcases List.mem_cons.mp hy with rfl|ht
    · rfl
    have h' := out ht
    have fix : R y = y := List.formPerm_apply_of_notMem (by simpa using h'.2 : y ∉ S.toList)
    rw [fix]
    exact (mem_filter.mp h'.1).2
  by_cases hx : x ∈ z :: T.toList
  · exact (agree _ (List.formPerm_apply_mem_of_mem hx)).trans (agree _ hx).symm
  · rw [List.formPerm_apply_of_notMem hx]

end Orbits

-- A rotation on all n² cells together with one correction of length n.
-- At most n old orbits occur because the representatives have distinct colors.
omit [NeZero n] in
theorem two_lists (A B : Cell n → Fin n) (ha : balanced A) (hb : balanced B)
    (hn : 1 < n) :
    ∃ u t : List (Cell n), u.Nodup ∧ t.Nodup ∧ u.length = n ∧ t.length = n*n ∧
      ∀ x, B (t.formPerm (u.formPerm x)) = A x := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (Cell n) := ⟨(0,0),(⟨1,hn⟩,0),by
    intro e
    have h := congrArg (fun p : Cell n => p.1.val) e
    exact Nat.zero_ne_one h⟩
  obtain ⟨f,hf,hc⟩ := combine_colors A B
    (compatible_exists A B (fun c => (ha c).trans (hb c).symm))
  obtain ⟨S,hS,hU⟩ := representatives f
  have hne : S.Nonempty := by
    obtain ⟨y,hy,-⟩ := hS (0,0)
    exact ⟨y,hy⟩
  have card : S.card ≤ n := by
    simpa using card_le_card_of_injOn A (t := univ) (fun _ _ => mem_univ _)
      (show Set.InjOn A ↑S from fun x hx y hy e => hU x hx y hy (hc x y e))
  obtain ⟨u,nd,len,agree⟩ := pad_cycle A S hne card ha
  obtain ⟨t,nt,lt,ht⟩ := full_list _ (connect f S hS hU)
  refine ⟨u.reverse,t,List.nodup_reverse.mpr nd,nt,by simpa using len,?_,?_⟩
  · simpa [Cell,Fintype.card_prod] using lt
  intro x
  rw [ht,List.formPerm_reverse,Perm.mul_apply,hf,← agree]
  exact congrArg A (u.formPerm.apply_symm_apply x)

/-! ## Realizing an ordered cycle by conjugation -/

open Equiv.Perm

def undo : Move n → Move n
  | .inl h => .inl (-h)
  | .inr v => .inr (-v)

lemma undo_step (s : Move n) (p : Cell n) : advance (advance p s) (undo s) = p := by
  cases s <;> simp [undo,advance,shiftRows,shiftColumns]

omit [NeZero n] in
lemma run_append (m k : List (Move n)) (x : Cell n) :
    run (m ++ k) x = run k (run m x) := by simp [run]

lemma run_backward (m : List (Move n)) (x : Cell n) :
    run (m.reverse.map undo) (run m x) = x := by
  induction m generalizing x with
  | nil => rfl
  | cons s m ih =>
    rw [List.reverse_cons,List.map_append,run_append]
    change advance (run (m.reverse.map undo) (run m (advance x s))) (undo s) = x
    rw [ih,undo_step]

lemma run_inj (m : List (Move n)) : Function.Injective (run m) :=
  Function.LeftInverse.injective (run_backward m)

lemma rotate_line (hn : 1 < n) (l : List (Cell n)) (hl : l.Nodup) (len : l.length = n) :
    ∃ m : List (Move n), m.length = 11 ∧ ∀ x, run m x = l.formPerm x := by
  let p (i : Fin n) := l.get (Fin.cast len.symm i)
  have hp : Function.Injective p := by
    intro i j h
    have e := hl.get_inj_iff.mp (show l.get (Fin.cast len.symm i) = l.get (Fin.cast len.symm j) from h)
    exact Fin.ext (congrArg (@Fin.val l.length) e)
  obtain ⟨m,hm,hit⟩ := route_five p hp
  let t : Fin n := ⟨1,hn⟩
  let h : Shifts n := fun i => if i=0 then t else 0
  have next (i : Fin n) : l.formPerm (p i) = p (i+t) := by
    have hi : i.val < l.length := len.symm ▸ i.isLt
    change l.formPerm l[i.val] = l[(i+t).val]'(by rw [len]; exact Fin.isLt _)
    rw [List.formPerm_apply_getElem l hl]
    congr 1
    rw [Fin.val_add,len]
  have conj (x : Cell n) : shiftRows h (run m x) = run m (l.formPerm x) := by
    by_cases a : (run m x).1 = 0
    · let j := (run m x).2
      have e : x = p j := run_inj m (by rw [hit]; exact Prod.ext a rfl)
      rw [e,next,hit,hit]
      simp [shiftRows,h]
    · have hx : x ∉ l := by
        intro hm'
        obtain ⟨i,hi⟩ := List.mem_iff_get.mp hm'
        let j := Fin.cast len i
        have e : p j = x := by simpa [p,j] using hi
        exact a (by rw [← e,hit])
      rw [List.formPerm_apply_of_notMem hx]
      simp [shiftRows,h,a]
  refine ⟨(m ++ [.inl h]) ++ m.reverse.map undo,by simp [hm],?_⟩
  intro x
  rw [run_append,run_append]
  change run _ (shiftRows h (run m x)) = _
  rw [conj,run_backward]

-- Adjacent factors share one endpoint. This costs n+1 rotations for
-- the cycle on n² cells, as n²−1 = (n+1)(n−1).
lemma long_cycle (hn : 1 < n) (k : ℕ) (l : List (Cell n)) (hl : l.Nodup)
    (len : l.length = k*(n-1)+1) :
    ∃ m : List (Move n), m.length = 11*k ∧ ∀ x, run m x = l.formPerm x := by
  induction k generalizing l with
  | zero =>
    simp only [zero_mul,zero_add] at len
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp len
    exact ⟨[],by simp,fun _ => rfl⟩
  | succ k ih =>
    rw [Nat.succ_mul] at len
    let a := l.take (n-1)
    have h : n-1 < l.length := by omega
    let z := l[n-1]
    let b := l.drop ((n-1)+1)
    have es : l = a ++ z :: b := by
      unfold a b z
      rw [← List.drop_eq_getElem_cons h,List.take_append_drop]
    have ea : a.length = n-1 := by simp [a,Nat.min_eq_left h.le]
    have h₁ : (a ++ [z]).Nodup := by
      have e : l = (a ++ [z]) ++ b := by rw [List.append_assoc,List.singleton_append]; exact es
      exact (List.nodup_append.mp (e ▸ hl)).1
    have h₂ : (z :: b).Nodup := (List.nodup_append.mp (es ▸ hl)).2.1
    have l₁ : (a ++ [z]).length = n := by simp only [List.length_append,List.length_singleton,ea]; omega
    have l₂ : (z :: b).length = k*(n-1)+1 := by
      have e := congrArg List.length es
      rw [List.length_append,ea] at e
      omega
    obtain ⟨m,hm,em⟩ := rotate_line hn _ h₁ l₁
    obtain ⟨p,hp,ep⟩ := ih (z :: b) h₂ l₂
    refine ⟨p ++ m,by rw [List.length_append,hp,hm]; omega,?_⟩
    intro x
    rw [run_append,em,ep]
    conv => rhs; rw [es,overlap]
    rfl

omit [NeZero n] in
theorem diameter (big : 1 < n) (A B : Cell n → Fin n) (ha : balanced A) (hb : balanced B) :
    ∃ m : List (Move n), m.length = 11*(n+2) ∧ ∀ x, B (run m x) = A x := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨u,t,hu,ht,nu,nt,colors⟩ := two_lists A B ha hb (by omega)
  obtain ⟨q,hq,eq⟩ := rotate_line (by omega) u hu nu
  have e : t.length = (n+1)*(n-1)+1 := by
    have sq : 0 < n*n := Nat.mul_pos (by omega) (by omega)
    rw [nt,Nat.mul_sub_left_distrib,Nat.mul_one,Nat.add_mul,Nat.one_mul]
    omega
  obtain ⟨p,hp,ep⟩ := long_cycle (by omega) _ t ht e
  refine ⟨q ++ p,by rw [List.length_append,hp,hq]; omega,?_⟩
  intro x
  rw [run_append,ep,eq,colors]

end
end Torus

theorem OMA.solution : OMA.R_mo_271115_R1.H2 := by
  intro n big _ _ A B ha hb
  obtain ⟨m,len,hm⟩ := Torus.diameter (by omega) A B ha hb
  exact ⟨m,by split <;> omega,hm⟩

