import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1
import Mathlib




-- Reused by lts-wiki: OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1.H2 states the same proposition as OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1.H2,
-- solved in proofs/AlspachConjecture.alspach_conjecture.R1.H3.R1.H3.R1.H2.R1.H2.lean (LTS 5886597). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5886597c3ec493562a608525c26f00d906f75936/proofs/AlspachConjecture.alspach_conjecture.R1.H3.R1.H3.R1.H2.R1.H2.lean (via LTS Wiki)

/-! Even-order cycle decompositions. -/

namespace OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1

open SimpleGraph AlspachConjecture Multiset
open scoped Classical

def H1 : Prop :=
  ∀ (n : ℕ), Even n → 16 ≤ n → ∀ [NeZero n],
    let K := completeGraph (Fin n)
    let G := fun w : ℕ => circulantGraph (G := Fin n) {d | d.val ∈ (if w=5 ∨ w=6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w)}
    let R := fun (g : SimpleGraph (Fin n)) (m : Multiset ℕ) => ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C=m
    let r := Multiset.replicate (α := ℕ)
    let F := fun w (b : Multiset ℕ) => ∃ J : K.Subgraph, J.IsPerfectMatching ∧ G w ≤ K \ J.spanningCoe ∧ R ((K \ J.spanningCoe) \ G w) b
    let M := fun m => ∃ J : K.Subgraph, J.IsPerfectMatching ∧ R (K \ J.spanningCoe) m
    (∀ (w x y z l : ℕ) (E : Multiset ℕ), 3 ≤ w ∧ w ≤ 8 → 2*w+1 ≤ n → (w=7 → 20 ≤ n) → (l=0 ∨ w=3 ∧ l=1) → E.card ≤ 1 → (∀ k∈E, 6 ≤ k ∧ k<n) → (w=5 → E=0 → x%10≠5 ∨ y≠0 ∨ 2≤z) → let m := r x 3+r y 4+r z 5+E+r l n; m.sum=w*n → R (G w) m) →
    (∀ w t q s h : ℕ, 2 ≤ w ∧ w ≤ 8 → w+3*t+4*q+5*s+h=n/2-1 → ((w≤3 ∧ t=0 ∧ q=0 ∧ s=0 ∧ 1≤h) ∨ (4≤w ∧ 2≤h ∧ (s=0 ∧ w≤7 ∨ t=0 ∧ q=0))) → ¬(n=26 ∧ w=7 ∧ t=1 ∧ h=2) → F w (r (t*n) 3+r (q*n) 4+r (s*n) 5+r h n)) →
    (∀ x h : ℕ, 2≤h → 3*x+h*n=n.choose 2-n/2 → M (r x 3+r h n)) →
    (∀ (x : ℕ) (b : Multiset ℕ), n%6=4 → 3*x+5=5*n → F 5 b → M ((r x 3+{5})+b)) →
    (n=26 → ∀ (x y z : ℕ) (E : Multiset ℕ), z≤2 → E.card≤1 → (∀ k∈E, 6≤k ∧ k<n) → let m := r x 3+r y 4+r z 5+E+r 0 n; m.sum=7*n → M (m+(r n 3+r 0 4+r 0 5+r 2 n))) →
    ∀ a : Multiset ℕ, (∀ k∈a, 3≤k ∧ k≤n) → a.sum=n.choose 2-n/2 → 2≤a.count n → ((a.filter (fun k => 6 ≤ k ∧ k<n)).card ≤ 1 ∧
  (3 ≤ a.count 5 → 2 * a.count 4 + 6 ≤ n) ∧
  (2 ≤ a.count 5 → 3 * a.count 3 + 10 ≤ n) ∧
  (1 ≤ a.count 4 → 1 ≤ a.count 5 → 3 * a.count 3 + 9 ≤ n) ∧
  (1 ≤ a.count 4 → ∀ x : ℕ, n ≤ x + 2 → x < n → a.count x = 0) ∧
  (1 ≤ a.count 5 → ∀ x : ℕ, n ≤ x + 4 → x < n → a.count x = 0)) → ∃ J : K.Subgraph, J.IsPerfectMatching ∧ R (K \ J.spanningCoe) a

def H2 : Prop :=
  ∀ (n : ℕ), Even n → 16 ≤ n → ∀ [NeZero n],
    let K := completeGraph (Fin n)
    let G := fun w : ℕ => circulantGraph (G := Fin n) {d | d.val ∈ (if w=5 ∨ w=6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w)}
    let R := fun (g : SimpleGraph (Fin n)) (m : Multiset ℕ) => ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C=m
    let r := Multiset.replicate (α := ℕ)
    let F := fun w (b : Multiset ℕ) => ∃ J : K.Subgraph, J.IsPerfectMatching ∧ G w ≤ K \ J.spanningCoe ∧ R ((K \ J.spanningCoe) \ G w) b
    let M := fun m => ∃ J : K.Subgraph, J.IsPerfectMatching ∧ R (K \ J.spanningCoe) m
    (∀ (w x y z l : ℕ) (E : Multiset ℕ), 3 ≤ w ∧ w ≤ 8 → 2*w+1 ≤ n → (w=7 → 20 ≤ n) → (l=0 ∨ w=3 ∧ l=1) → E.card ≤ 1 → (∀ k∈E, 6 ≤ k ∧ k<n) → (w=5 → E=0 → x%10≠5 ∨ y≠0 ∨ 2≤z) → let m := r x 3+r y 4+r z 5+E+r l n; m.sum=w*n → R (G w) m) →
    (∀ w t q s h : ℕ, 2 ≤ w ∧ w ≤ 8 → w+3*t+4*q+5*s+h=n/2-1 → ((w≤3 ∧ t=0 ∧ q=0 ∧ s=0 ∧ 1≤h) ∨ (4≤w ∧ 2≤h ∧ (s=0 ∧ w≤7 ∨ t=0 ∧ q=0))) → ¬(n=26 ∧ w=7 ∧ t=1 ∧ h=2) → F w (r (t*n) 3+r (q*n) 4+r (s*n) 5+r h n)) →
    ∀ x h : ℕ, 2≤h → 3*x+h*n=n.choose 2-n/2 → M (r x 3+r h n)

def H3 : Prop :=
  ∀ (n : ℕ), Even n → 16 ≤ n → ∀ [NeZero n],
    let K := completeGraph (Fin n)
    let G := fun w : ℕ => circulantGraph (G := Fin n) {d | d.val ∈ (if w=5 ∨ w=6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w)}
    let R := fun (g : SimpleGraph (Fin n)) (m : Multiset ℕ) => ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C=m
    let r := Multiset.replicate (α := ℕ)
    let F := fun w (b : Multiset ℕ) => ∃ J : K.Subgraph, J.IsPerfectMatching ∧ G w ≤ K \ J.spanningCoe ∧ R ((K \ J.spanningCoe) \ G w) b
    let M := fun m => ∃ J : K.Subgraph, J.IsPerfectMatching ∧ R (K \ J.spanningCoe) m
    ∀ (x : ℕ) (b : Multiset ℕ), n%6=4 → 3*x+5=5*n → F 5 b → M ((r x 3+{5})+b)

def H4 : Prop :=
  ∀ (n : ℕ), Even n → 16 ≤ n → ∀ [NeZero n],
    let K := completeGraph (Fin n)
    let G := fun w : ℕ => circulantGraph (G := Fin n) {d | d.val ∈ (if w=5 ∨ w=6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w)}
    let R := fun (g : SimpleGraph (Fin n)) (m : Multiset ℕ) => ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C=m
    let r := Multiset.replicate (α := ℕ)
    let M := fun m => ∃ J : K.Subgraph, J.IsPerfectMatching ∧ R (K \ J.spanningCoe) m
    (∀ (w x y z l : ℕ) (E : Multiset ℕ), 3 ≤ w ∧ w ≤ 8 → 2*w+1 ≤ n → (w=7 → 20 ≤ n) → (l=0 ∨ w=3 ∧ l=1) → E.card ≤ 1 → (∀ k∈E, 6 ≤ k ∧ k<n) → (w=5 → E=0 → x%10≠5 ∨ y≠0 ∨ 2≤z) → let m := r x 3+r y 4+r z 5+E+r l n; m.sum=w*n → R (G w) m) →
    n=26 → ∀ (x y z : ℕ) (E : Multiset ℕ), z≤2 → E.card≤1 → (∀ k∈E, 6≤k ∧ k<n) → let m := r x 3+r y 4+r z 5+E+r 0 n; m.sum=7*n → M (m+(r n 3+r 0 4+r 0 5+r 2 n))

theorem main : H1 → H2 → H3 → H4 → OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1.H2 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1.H2]
  intro assemble pure five special n ev hn inst small bulk
  exact assemble n ev hn small bulk (pure n ev hn small bulk) (five n ev hn) (special n ev hn small)

end OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1

namespace Isol1



/-! Even-order cycle decompositions. -/

/- Ancestor -/
section
namespace TwoHams

abbrev rep (k d : ℕ) := Multiset.replicate k d

def parts (x y z : ℕ) := rep x 3 + rep y 4 + rep z 5

def middle (n : ℕ) (a : Multiset ℕ) := a.filter fun x => 6 ≤ x ∧ x < n

def Ancestor (n : ℕ) (a : Multiset ℕ) : Prop :=
  (middle n a).card ≤ 1 ∧
  (3 ≤ a.count 5 → 2 * a.count 4 + 6 ≤ n) ∧
  (2 ≤ a.count 5 → 3 * a.count 3 + 10 ≤ n) ∧
  (1 ≤ a.count 4 → 1 ≤ a.count 5 → 3 * a.count 3 + 9 ≤ n) ∧
  (1 ≤ a.count 4 → ∀ x : ℕ, n ≤ x + 2 → x < n → a.count x = 0) ∧
  (1 ≤ a.count 5 → ∀ x : ℕ, n ≤ x + 4 → x < n → a.count x = 0)

theorem normal_form {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n)
    (bounds : ∀ x ∈ a, 3 ≤ x ∧ x ≤ n) :
    a = parts (a.count 3) (a.count 4) (a.count 5) + middle n a + rep (a.count n) n := by
  ext x
  simp only [parts, rep, middle, Multiset.count_add, Multiset.count_replicate,
    Multiset.count_filter]
  by_cases hx : x ∈ a
  · obtain ⟨lo, hi⟩ := bounds x hx
    split_ifs <;> grind
  · have h := Multiset.count_eq_zero.mpr hx
    split_ifs <;> simp_all

theorem middle_sum_lt {n : ℕ} {a : Multiset ℕ} (hn : 0 < n)
    (h : (middle n a).card ≤ 1) : (middle n a).sum < n := by
  rcases Nat.eq_zero_or_pos (middle n a).card with hz | hp
  · simp_all
  · obtain ⟨k, hk⟩ := Multiset.card_eq_one.mp (show (middle n a).card = 1 by omega)
    have hmem : k ∈ middle n a := by simp [hk]
    have hlt := (Multiset.mem_filter.mp hmem).2.2
    simpa [hk] using hlt

@[simp] theorem sum_parts (x y z : ℕ) : (parts x y z).sum = 3*x + 4*y + 5*z := by
  simp [parts, rep, Nat.mul_comm]

end TwoHams
end

/- Selection -/
section
namespace TwoHams

structure Selection (w p q r d : ℕ) (few other : Prop) where
  i : ℕ
  j : ℕ
  k : ℕ
  l : ℕ
  t : ℕ
  u : ℕ
  v : ℕ
  h : ℕ
  p_eq : p = i+t
  q_eq : q = j+u
  r_eq : r = k+v
  d_eq : d = l+h
  size : ℕ
  width : size = w + 3*i + 4*j + 5*k + l
  range : 2 ≤ size ∧ size ≤ 8
  low : few → size ≤ 7
  tiny : size ≤ 3 → t = 0 ∧ u = 0 ∧ v = 0 ∧ 1 ≤ h ∧ l ≤ 1
  two : size = 2 → l = 1
  large : 4 ≤ size → 2 ≤ h ∧ l = 0
  types : (few → v = 0) ∧ (¬ few → t = 0 ∧ u = 0)
  exception : size = 5 → 0 < j ∨ 0 < k ∨ other

theorem select_blocks {w p q r d : ℕ} {few other : Prop}
    (hw : w ≤ 8) (hlow : few → w ≤ 7) (hd : 2 ≤ d)
    (types : (few → r = 0) ∧ (¬ few → p = 0 ∧ q = 0))
    (nontri : q = 0 → r = 0 → other)
    (pos : other → 0 < w) (triWidth : ¬ other → w ≤ 2) :
    Nonempty (Selection w p q r d few other) := by
  classical
  obtain ⟨rf, pq⟩ := types
  by_cases big : 4 ≤ w
  · refine ⟨⟨0,0,0,0,p,q,r,d,by omega,by omega,by omega,by omega,w,by omega,
      by omega,hlow,?_,?_,?_,⟨rf,pq⟩,?_⟩⟩
    all_goals grind
  by_cases hq : 0 < q
  · refine ⟨⟨0,1,0,0,p,q-1,r,d,by omega,by omega,by omega,by omega,w+4,by omega,
      by omega,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals grind
  by_cases hr : 0 < r
  · refine ⟨⟨0,0,1,0,p,q,r-1,d,by omega,by omega,by omega,by omega,w+5,by omega,
      by omega,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals grind
  have ho := nontri (by omega) (by omega)
  have hpw := pos ho
  by_cases hp : 0 < p
  · refine ⟨⟨1,0,0,0,p-1,q,r,d,by omega,by omega,by omega,by omega,w+3,by omega,
      by omega,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals grind
  by_cases addHam : w ≤ 2
  · refine ⟨⟨0,0,0,1,p,q,r,d-1,by omega,by omega,by omega,by omega,w+1,by omega,
      by omega,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals grind
  · refine ⟨⟨0,0,0,0,p,q,r,d,by omega,by omega,by omega,by omega,w,by omega,
      by omega,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals grind

end TwoHams
end

/- MsLemma -/
section
namespace TwoHams

def smallList (n x y z l : ℕ) (E : Multiset ℕ) := parts x y z + E + rep l n

def bulk (n t q r h : ℕ) := parts (t*n) (q*n) (r*n) + rep h n

structure Partition (n : ℕ) (a : Multiset ℕ) where
  x : ℕ
  y : ℕ
  z : ℕ
  l : ℕ
  t : ℕ
  q : ℕ
  r : ℕ
  h : ℕ
  w : ℕ
  split : a = smallList n x y z l (middle n a) + bulk n t q r h
  sum_small : (smallList n x y z l (middle n a)).sum = w*n
  widths : 2 ≤ w ∧ w ≤ 8
  few_width : a.count 5 ≤ 2 → w ≤ 7
  tiny : w ≤ 3 → t = 0 ∧ q = 0 ∧ r = 0 ∧ 1 ≤ h ∧ l ≤ 1
  two : w = 2 → l = 1
  large : 4 ≤ w → 2 ≤ h ∧ l = 0
  types : (a.count 5 ≤ 2 → r = 0) ∧ (¬ a.count 5 ≤ 2 → t = 0 ∧ q = 0)
  exception : w = 5 → 0 < y + z + (middle n a).sum

private theorem count_split (c n i t : ℕ) (ht : c / n = i + t) :
    c = (c % n + i*n) + t*n := by
  have := Nat.mod_add_div c n
  rw [ht, Nat.mul_add] at this
  simpa [Nat.mul_comm, Nat.add_assoc] using this.symm

private theorem reassemble (n x y z d i j k l t q r h : ℕ) (E : Multiset ℕ)
    (A : x = x % n + i*n + t*n) (B : y = y % n + j*n + q*n)
    (C : z = z % n + k*n + r*n) (D : d = l+h) :
    parts x y z + E + rep d n =
    smallList n (x%n+i*n) (y%n+j*n) (z%n+k*n) l E + bulk n t q r h := by
  unfold parts smallList bulk
  unfold parts
  nth_rw 1 [A]
  nth_rw 1 [B]
  nth_rw 1 [C]
  rw [D]
  simp only [rep, Multiset.replicate_add]
  abel

private theorem middle_zero {n : ℕ} {a : Multiset ℕ} (h : (middle n a).card ≤ 1)
    (hs : (middle n a).sum = 0) : middle n a = 0 := by
  by_contra hn
  have hc : (middle n a).card ≠ 0 := by simpa using hn
  obtain ⟨v, hv⟩ := Multiset.card_eq_one.mp (show (middle n a).card = 1 by omega)
  have hm : v ∈ middle n a := by simp [hv]
  have := (Multiset.mem_filter.mp hm).2.1
  simp [hv] at hs
  omega

end TwoHams
end

/- EvenPartition -/
section
namespace TwoHams

theorem even_edge_budget {n : ℕ} (even : Even n) :
    n.choose 2 - n/2 = n * (n/2-1) := by
  obtain ⟨k,rfl⟩ := even
  cases k with
  | zero => decide
  | succ k =>
    rw [Nat.choose_two_right]
    have h : k+1+(k+1) = 2*(k+1) := by omega
    rw [h, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    have e : 2*(k+1)-1 = 2*k+1 := by omega
    rw [e, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    simp only [Nat.add_sub_cancel]
    rw [Nat.mul_add,Nat.mul_one,Nat.add_sub_cancel]
    ring

theorem residual_width_even {n : ℕ} {a : Multiset ℕ} (even : Even n) (hn : 15 ≤ n)
    (bounds : ∀ x ∈ a, 3 ≤ x ∧ x ≤ n) (total : a.sum = n.choose 2 - n/2)
    (anc : Ancestor n a) :
    ∃ w : ℕ, 3 * (a.count 3 % n) + 4 * (a.count 4 % n) + 5 * (a.count 5 % n) +
      (middle n a).sum = w * n ∧ w ≤ 8 ∧ (a.count 5 ≤ 2 → w ≤ 7) := by
  have h := congrArg Multiset.sum (normal_form hn bounds)
  simp only [Multiset.sum_add, sum_parts, rep, Multiset.sum_replicate, smul_eq_mul,
    total, even_edge_budget even] at h
  let c := fun i => a.count i
  change n * (n / 2 - 1) = 3*c 3 + 4*c 4 + 5*c 5 + (middle n a).sum + c n*n at h
  let e := 3*(c 3 % n) + 4*(c 4 % n) + 5*(c 5 % n) + (middle n a).sum
  let b := 3*(c 3 / n) + 4*(c 4 / n) + 5*(c 5 / n) + c n
  have splitSum : n * (n / 2 - 1) = e + n*b := by
    rw [h]
    dsimp [e, b]
    have h3 := Nat.mod_add_div (c 3) n
    have h4 := Nat.mod_add_div (c 4) n
    have h5 := Nat.mod_add_div (c 5) n
    nlinarith only [h3, h4, h5]
  have hdvd : n ∣ e := (Nat.dvd_add_iff_left (Nat.dvd_mul_right n b)).mpr
    (splitSum ▸ Nat.dvd_mul_right n (n / 2 - 1))
  obtain ⟨w, hw⟩ := hdvd
  refine ⟨w, hw.trans (Nat.mul_comm ..), ?_⟩
  have pos : 0 < n := by omega
  have h3 := Nat.mod_lt (c 3) pos
  have h4 := Nat.mod_lt (c 4) pos
  have h5 := Nat.mod_lt (c 5) pos
  have l3 := Nat.mod_le (c 3) n
  have l4 := Nat.mod_le (c 4) n
  have l5 := Nat.mod_le (c 5) n
  have small := middle_sum_lt pos anc.1
  obtain ⟨_, A, B, C, _, _⟩ := anc
  change 3 ≤ c 5 → 2*c 4+6 ≤ n at A
  change 2 ≤ c 5 → 3*c 3+10 ≤ n at B
  change 1 ≤ c 4 → 1 ≤ c 5 → 3*c 3+9 ≤ n at C
  have low (hl : c 5 ≤ 2) : e < n * 8 := by dsimp [e]; omega
  have high : e < n * 9 := by
    by_cases hl : c 5 ≤ 2
    · have := low hl; omega
    · dsimp [e]; omega
  constructor
  · rw [hw] at high
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left high)
  · intro hl
    have hlow := low hl
    rw [hw] at hlow
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hlow)

theorem msLemma_even {n : ℕ} {a : Multiset ℕ} (even : Even n) (hn : 15 ≤ n)
    (bounds : ∀ x ∈ a, 3 ≤ x ∧ x ≤ n) (total : a.sum = n.choose 2 - n/2)
    (hams : 2 ≤ a.count n) (anc : Ancestor n a)
    (nonpure : ¬ ∃ x d, a = rep x 3 + rep d n) : Nonempty (Partition n a) := by
  let c := fun i => a.count i
  let E := middle n a
  let other := 0 < c 4 % n + c 5 % n + E.sum
  have posN : 0 < n := by omega
  obtain ⟨w, hw, hwidth, hfew⟩ := residual_width_even even hn bounds total anc
  change 3*(c 3 % n)+4*(c 4 % n)+5*(c 5 % n)+E.sum = w*n at hw
  have types : (c 5 ≤ 2 → c 5 / n = 0) ∧ (¬ c 5 ≤ 2 → c 3 / n = 0 ∧ c 4 / n = 0) := by
    obtain ⟨_, A, B, _, _, _⟩ := anc
    change 3 ≤ c 5 → 2*c 4+6 ≤ n at A
    change 2 ≤ c 5 → 3*c 3+10 ≤ n at B
    exact ⟨fun _ => Nat.div_eq_of_lt (by omega), fun _ =>
      ⟨Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)⟩⟩
  have nontri (hq : c 4 / n = 0) (hr : c 5 / n = 0) : other := by
    by_contra! hf
    change ¬ 0 < c 4 % n + c 5 % n + E.sum at hf
    have A := Nat.mod_add_div (c 4) n
    have B := Nat.mod_add_div (c 5) n
    rw [hq, Nat.mul_zero] at A
    rw [hr, Nat.mul_zero] at B
    have h4 : a.count 4 = 0 := show c 4 = 0 by omega
    have h5 : a.count 5 = 0 := show c 5 = 0 by omega
    have he := middle_zero anc.1 (show E.sum = 0 by omega)
    exact nonpure ⟨a.count 3, a.count n, (normal_form hn bounds).trans (by simp [parts, h4, h5, he, rep])⟩
  have pos (h : other) : 0 < w := by
    change 0 < c 4 % n + c 5 % n + E.sum at h
    by_contra! hz
    have : w = 0 := by omega
    simp [this] at hw
    omega
  have triWidth (h : ¬ other) : w ≤ 2 := by
    change ¬ 0 < c 4 % n + c 5 % n + E.sum at h
    have : w*n < 3*n := by have := Nat.mod_lt (c 3) posN; omega
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right this)
  obtain ⟨s⟩ := select_blocks hwidth hfew hams types nontri pos triWidth
  refine ⟨⟨c 3 % n + s.i*n, c 4 % n + s.j*n, c 5 % n + s.k*n, s.l,
    s.t, s.u, s.v, s.h, s.size, ?_, ?_, s.range, s.low, s.tiny, s.two,
    s.large, s.types, ?_⟩⟩
  · exact (normal_form hn bounds).trans (reassemble _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (count_split _ _ _ _ s.p_eq) (count_split _ _ _ _ s.q_eq)
      (count_split _ _ _ _ s.r_eq) s.d_eq)
  · simp only [smallList, Multiset.sum_add, sum_parts, rep, Multiset.sum_replicate,
      smul_eq_mul, s.width]
    change 3 * _ + 4 * _ + 5 * _ + E.sum + _ = _
    nlinarith only [hw]
  · intro hs
    rcases s.exception hs with hj | hk | he
    · have := Nat.mul_pos hj posN; omega
    · have := Nat.mul_pos hk posN; omega
    · change 0 < c 4 % n + c 5 % n + E.sum at he
      change 0 < _ + _ + E.sum
      omega

end TwoHams
end

/- Circulant -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

def Circulant (n : ℕ) [NeZero n] (S : Finset ℕ) : SimpleGraph (Fin n) :=
  circulantGraph {d | d.val ∈ S}

open Classical in
def Realizes {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (m : Multiset ℕ) : Prop :=
  ∃ C : Multiset (Cycle G), IsCycleDecomposition G C ∧ lengths C = m

variable {V : Type*} {G H K : SimpleGraph V}

def liftCycle (h : G ≤ K) (c : Cycle G) : Cycle K :=
  ⟨c.base, c.walk.mapLe h, c.isCycle.map (by exact Function.injective_id)⟩

@[simp] theorem lift_edges (h : G ≤ K) (c : Cycle G) :
    (liftCycle h c).edges = c.edges := c.walk.edges_mapLe_eq_edges h

@[simp] theorem lift_length (h : G ≤ K) (c : Cycle G) :
    (liftCycle h c).length = c.length := c.walk.length_mapLe h

open Classical in
private theorem count_lift [DecidableEq V] (h : G ≤ K) (C : Multiset (Cycle G)) (e : Sym2 V) :
    ((C.map (liftCycle h)).filter fun c => e ∈ c.edges).card =
      (C.filter fun c => e ∈ c.edges).card := by
  induction C using Multiset.induction_on with
  | empty => simp
  | cons a s ih => by_cases he : e ∈ a.edges <;> simp [he, ih]

open Classical in
private theorem count_edges [Fintype V] [DecidableEq V] (C : Multiset (Cycle G)) (hc : IsCycleDecomposition G C)
    (e : Sym2 V) : (C.filter fun c => e ∈ c.edges).card = if e ∈ G.edgeSet then 1 else 0 := by
  split_ifs with he
  · exact hc e (mem_edgeFinset.mpr he)
  · suffices C.filter (fun c => e ∈ c.edges) = 0 by simp [this]
    apply Multiset.eq_zero_iff_forall_notMem.mpr
    intro c hc'
    exact he (c.walk.edges_subset_edgeSet (Multiset.mem_filter.mp hc').2)

theorem join [Fintype V] [DecidableEq V] {m r : Multiset ℕ} (hg : G ≤ K) (hh : H ≤ K)
    (partition : ∀ e ∈ K.edgeSet, e ∈ H.edgeSet ↔ e ∉ G.edgeSet)
    (a : Realizes G m) (b : Realizes H r) : Realizes K (m + r) := by
  classical
  obtain ⟨A, hA, rfl⟩ := a
  obtain ⟨B, hB, rfl⟩ := b
  refine ⟨A.map (liftCycle hg) + B.map (liftCycle hh), ?_, ?_⟩
  · intro e he
    rw [Multiset.filter_add, Multiset.card_add, count_lift, count_lift,
      count_edges A hA, count_edges B hB]
    have := partition e (mem_edgeFinset.mp he)
    split_ifs <;> tauto
  · simp [lengths, Multiset.map_map]

end TwoHams
end

/- SmallSpec -/
section
namespace TwoHams

def jumps (w : ℕ) : Finset ℕ :=
  if w = 5 ∨ w = 6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w

end TwoHams
end

/- MatchingCoordinates -/
section
namespace BHP
open SimpleGraph

end BHP
end

/- Relabel -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

def relabelCycle (f : G ≃g H) (c : Cycle G) : Cycle H :=
  ⟨f c.base, c.walk.map f.toHom, c.isCycle.map f.injective⟩

@[simp] theorem relabel_length (f : G ≃g H) (c : Cycle G) :
    (relabelCycle f c).length = c.length := c.walk.length_map _

theorem relabel_edges (f : G ≃g H) (c : Cycle G) (e : Sym2 V) :
    Sym2.map f e ∈ (relabelCycle f c).edges ↔ e ∈ c.edges := by
  change _ ∈ (c.walk.map f.toHom).edges ↔ _
  rw [Walk.edges_map, List.mem_map]
  exact ⟨fun ⟨d,hd,he⟩ => (Sym2.map.injective f.injective he) ▸ hd,
    fun h => ⟨e,h,rfl⟩⟩

theorem relabel [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (f : G ≃g H) {m : Multiset ℕ} (hm : Realizes G m) : Realizes H m := by
  classical
  obtain ⟨C,hC,rfl⟩ := hm
  refine ⟨C.map (relabelCycle f), ?_, ?_⟩
  · intro e he
    induction e using Sym2.ind with
    | h x y =>
      obtain ⟨u,rfl⟩ := f.surjective x
      obtain ⟨v,rfl⟩ := f.surjective y
      have hg : s(u,v) ∈ G.edgeFinset :=
        mem_edgeFinset.mpr (f.map_rel_iff.mp (mem_edgeFinset.mp he))
      change (Multiset.filter (fun c : Cycle H => Sym2.map f s(u,v) ∈ c.edges) _).card = 1
      rw [Multiset.filter_map, Multiset.card_map]
      simpa only [Function.comp_def, relabel_edges] using hC s(u,v) hg
  · simp [lengths, Multiset.map_map]

end TwoHams
end

/- EvenMatching -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

end TwoHams
end

/- EvenComplement -/
section
open SimpleGraph
namespace TwoHams

def MatchedRealizes (n : ℕ) (a : Multiset ℕ) : Prop :=
  ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
    Realizes (completeGraph (Fin n) \ J.spanningCoe) a

def ExtendsCirculant (n : ℕ) [NeZero n] (w : ℕ) (b : Multiset ℕ) : Prop :=
  ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
    Circulant n (jumps w) ≤ completeGraph (Fin n) \ J.spanningCoe ∧
    Realizes ((completeGraph (Fin n) \ J.spanningCoe) \ Circulant n (jumps w)) b

theorem ExtendsCirculant.join_small {n w : ℕ} [NeZero n] {a b : Multiset ℕ}
    (bulkPart : ExtendsCirculant n w b) (small : Realizes (Circulant n (jumps w)) a) :
    MatchedRealizes n (a+b) := by
  obtain ⟨J,hJ,sub,rest⟩ := bulkPart
  refine ⟨J,hJ,join sub sdiff_le ?_ small rest⟩
  intro e he
  induction e using Sym2.ind with
  | h x y => exact and_iff_right he

end TwoHams
end

/- BlockLayout -/
section
namespace TwoHams

abbrev Tile := ℕ × ℕ

def Tile.contains (z : Tile) (p : ℕ) : Prop := z.1 ≤ p ∧ p < z.1+z.2

theorem lay_blocks (m : Multiset ℕ) (lo : ∀ k ∈ m, 3 ≤ k) (b : ℕ) :
    ∃ B : Finset Tile, B.val.map Prod.snd = m ∧
      (∀ z ∈ B, b ≤ z.1 ∧ 3 ≤ z.2 ∧ z.1+z.2 ≤ b+m.sum) ∧
      ∀ p, b ≤ p → p < b+m.sum → ∃! z, z ∈ B ∧ z.contains p := by
  induction m using Multiset.induction_on generalizing b with
  | empty => exact ⟨∅,rfl,by simp,by simp⟩
  | cons k m ih =>
    have hk := lo k (Multiset.mem_cons_self ..)
    obtain ⟨B, lengths, bounds, cover⟩ :=
      ih (fun j hj => lo j (Multiset.mem_cons_of_mem hj)) (b+k)
    have fresh : (b,k) ∉ B := fun h => by have := (bounds _ h).1; dsimp at this; omega
    refine ⟨insert (b,k) B,?_,?_,?_⟩
    · rw [Finset.insert_val_of_notMem fresh,Multiset.map_cons,lengths]
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl|hz
      · simp [hk]
      · obtain ⟨a,c,d⟩ := bounds z hz
        simp only [Multiset.sum_cons]
        omega
    · intro p hp hp'
      simp only [Multiset.sum_cons] at hp'
      by_cases lt : p < b+k
      · refine ⟨(b,k),⟨Finset.mem_insert_self ..,hp,lt⟩,?_⟩
        rintro z ⟨hz,inside⟩
        rcases Finset.mem_insert.mp hz with h|hz
        · exact h
        · have := (bounds z hz).1
          have := inside.1
          omega
      · obtain ⟨z,⟨hz,he⟩,unique⟩ := cover p (by omega) (by omega)
        refine ⟨z,⟨Finset.mem_insert_of_mem hz,he⟩,?_⟩
        rintro u ⟨hu,inside⟩
        rcases Finset.mem_insert.mp hu with rfl|hu
        · exact (lt inside.2).elim
        · exact unique u ⟨hu,inside⟩

end TwoHams
end

/- BlockBoundaries -/
section
namespace TwoHams

structure Tiling (n : ℕ) where
  tiles : Finset Tile
  bounds : ∀ z ∈ tiles, 3 ≤ z.2 ∧ z.1+z.2 ≤ n
  cover : ∀ p < n, ∃! z, z ∈ tiles ∧ z.contains p

namespace Tiling

variable {n : ℕ} [NeZero n] (T : Tiling n)

def cut (p : Fin n) := ∃ z ∈ T.tiles, z.1 = p.val

omit [NeZero n] in
theorem cut_iff {z : Tile} (hz : z ∈ T.tiles) {p : Fin n} (hp : z.contains p.val) :
    T.cut p ↔ z.1 = p.val := by
  refine ⟨?_,fun h => ⟨z,hz,h⟩⟩
  rintro ⟨w,hw,eq⟩
  have wb := T.bounds w hw
  have inside : w.contains p.val := by unfold Tile.contains; omega
  have same := (T.cover _ p.isLt).unique (show w ∈ T.tiles ∧ w.contains p.val from ⟨hw,inside⟩) ⟨hz,hp⟩
  exact same ▸ eq

private theorem next_val (hn : 3 ≤ n) (p : Fin n) :
    (p+1).val = if p.val+1 < n then p.val+1 else 0 := by
  have one : (1 : Fin n).val = 1 := by
    change 1%n = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add_eq_ite,one]
  split_ifs <;> have := p.isLt <;> omega

theorem cut_next (hn : 3 ≤ n) {z : Tile} (hz : z ∈ T.tiles) {p : Fin n}
    (hp : z.contains p.val) : T.cut (p+1) ↔ p.val+1 = z.1+z.2 := by
  have zb := T.bounds z hz
  obtain ⟨l,r⟩ := hp
  by_cases inner : p.val+1 < z.1+z.2
  · have v : (p+1).val = p.val+1 := by rw [next_val hn,if_pos (by omega)]
    rw [T.cut_iff hz (show z.contains (p+1).val from ⟨by omega,by omega⟩),v]
    omega
  · have last : p.val+1 = z.1+z.2 := by omega
    refine iff_of_true ?_ last
    obtain ⟨w,⟨hw,wl,wr⟩,_⟩ := T.cover (p+1).val (p+1).isLt
    refine ⟨w,hw,?_⟩
    rw [next_val hn] at wl wr ⊢
    split_ifs at wl wr ⊢ with h
    · by_contra ne
      have both : w.contains p.val := ⟨by omega,by omega⟩
      have same := (T.cover _ p.isLt).unique (show w ∈ T.tiles ∧ w.contains p.val from ⟨hw,both⟩)
        (show z ∈ T.tiles ∧ z.contains p.val from ⟨hz,l,r⟩)
      subst w
      omega
    · omega

theorem cut_two (hn : 3 ≤ n) {z : Tile} (hz : z ∈ T.tiles) {p : Fin n}
    (hp : z.contains p.val) : T.cut (p+1+1) ↔ p.val+2 = z.1+z.2 := by
  have zb := T.bounds z hz
  have l := hp.1
  have r := hp.2
  by_cases inner : p.val+1 < z.1+z.2
  · have v : (p+1).val = p.val+1 := by rw [next_val hn,if_pos (by omega)]
    rw [T.cut_next hn hz (show z.contains (p+1).val from ⟨by omega,by omega⟩),v]
  · have cut1 := (T.cut_next hn hz hp).mpr (by omega)
    obtain ⟨w,hw,eq⟩ := cut1
    have wb := T.bounds w hw
    have inside : w.contains (p+1).val := ⟨by omega,by omega⟩
    rw [T.cut_next hn hw inside]
    omega

theorem apart (hn : 3 ≤ n) (p : Fin n) (cut : T.cut p) : ¬ T.cut (p+1) ∧ ¬ T.cut (p+1+1) := by
  obtain ⟨z,⟨hz,inside⟩,_⟩ := T.cover p.val p.isLt
  have c := (T.cut_iff hz inside).mp cut
  have b := T.bounds z hz
  rw [T.cut_next hn hz inside,T.cut_two hn hz inside]
  omega

end Tiling
end TwoHams
end

/- Difference -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams

variable {n : ℕ} [NeZero n] {S : Finset ℕ}

def Short (n : ℕ) (S : Finset ℕ) : Prop := ∀ d ∈ S, 0 < d ∧ 2*d < n

def stepEdge (p : Fin n) (d : ℕ) : Sym2 (Fin n) := s(p, p + (d : Fin n))

theorem step_unique {p q : Fin n} {d f : ℕ} (hd : 0 < d ∧ 2*d < n)
    (hf : 0 < f ∧ 2*f < n) (he : stepEdge p d = stepEdge q f) : p = q ∧ d = f := by
  rcases Sym2.eq_iff.mp he with ⟨rfl,h⟩ | ⟨h,h'⟩
  · have hc := congrArg Fin.val (add_left_cancel h)
    simp only [Fin.val_natCast, Nat.mod_eq_of_lt (show d < n by omega),
      Nat.mod_eq_of_lt (show f < n by omega)] at hc
    exact ⟨rfl,hc⟩
  · have hz : ((f+d : ℕ) : Fin n) = 0 := by
      push_cast
      rw [h, add_assoc] at h'
      exact add_left_cancel (h'.trans (add_zero q).symm)
    have hz' := congrArg Fin.val hz
    simp only [Fin.val_natCast, Nat.mod_eq_of_lt (show f+d < n by omega), Fin.val_zero] at hz'
    omega

theorem circulant_edge_iff (short : Short n S) (e : Sym2 (Fin n)) :
    e ∈ (Circulant n S).edgeSet ↔ ∃ d ∈ S, ∃ p : Fin n, e = stepEdge p d := by
  induction e using Sym2.ind with
  | h a b =>
    change (a ≠ b ∧ ((a-b).val ∈ S ∨ (b-a).val ∈ S)) ↔ _
    constructor
    · rintro ⟨_,hab|hba⟩
      · exact ⟨_,hab,b,by simp [stepEdge]⟩
      · exact ⟨_,hba,a,by simp [stepEdge]⟩
    · rintro ⟨d,hd,p,he⟩
      obtain ⟨dp,db⟩ := short d hd
      have val : ((d : Fin n)).val = d := Nat.mod_eq_of_lt (by omega)
      have nz : (d : Fin n) ≠ 0 := by intro hz; rw [hz] at val; simp at val; omega
      rcases Sym2.eq_iff.mp he with ⟨ha,hb⟩|⟨ha,hb⟩ <;> subst a <;> subst b <;> simp_all

def shift (t : Fin n) : Circulant n S →g Circulant n S where
  toFun x := x+t
  map_rel' := (circulantGraph_adj_translate).mpr

def shiftCycle (t : Fin n) (c : Cycle (Circulant n S)) : Cycle (Circulant n S) :=
  ⟨c.base+t, c.walk.map (shift t), c.isCycle.map (add_left_injective t)⟩

@[simp] theorem shift_length (t : Fin n) (c : Cycle (Circulant n S)) :
    (shiftCycle t c).length = c.length := c.walk.length_map _

end TwoHams
end

/- HamiltonSteps -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams

private theorem cycle_graph_ham {n : ℕ} (hn : 3 ≤ n) : Realizes (cycleGraph n) {n} := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3,by omega⟩
  classical
  let c : Cycle (cycleGraph (k+3)) := ⟨_,cycleGraph.cycle k,cycleGraph.isCycle_cycle⟩
  have hc : c.edges.toFinset = (cycleGraph (k+3)).edgeFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      exact mem_edgeFinset.mpr (c.walk.edges_subset_edgeSet (List.mem_toFinset.mp he))
    · have h := (cycleGraph (k+3)).sum_degrees_eq_twice_card_edges
      simp only [cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at h
      change (k+3)*2 = 2*(cycleGraph (k+3)).edgeFinset.card at h
      rw [List.card_toFinset, List.dedup_eq_self.mpr (show c.edges.Nodup from c.isCycle.edges_nodup)]
      change _ ≤ (cycleGraph.cycle k).edges.length
      rw [Walk.length_edges, cycleGraph.length_cycle]
      omega
  refine ⟨{c}, ?_, ?_⟩
  · intro e he
    have he' : e ∈ (cycleGraph (k+3)).edgeFinset := by
      convert he using 0
      congr!
    have hem : e ∈ c.edges := List.mem_toFinset.mp (hc ▸ he')
    rw [Multiset.filter_singleton, if_pos hem, Multiset.card_singleton]
  · simp [lengths,c, SimpleGraph.Cycle.length]

variable {n : ℕ} [NeZero n]

private theorem coprime_injective {d : ℕ} (hn : d.Coprime n) :
    Function.Injective (fun x : Fin n => (d : Fin n)*x) := by
  intro x y h
  have hmod : d*x.val ≡ d*y.val [MOD n] := by
    have h' := congrArg Fin.val h
    simpa [Nat.ModEq, Fin.val_mul] using h'
  exact Fin.ext ((hmod.cancel_left_of_coprime hn.symm).eq_of_lt_of_lt x.isLt y.isLt)

theorem single_ham {d : ℕ} (hs : 0 < d ∧ 2*d < n) (hd : d.Coprime n) :
    Realizes (Circulant n {d}) {n} := by
  let f := fun x : Fin n => (d : Fin n)*x
  have hi : Function.Injective f := coprime_injective hd
  have val : ((d : Fin n)).val = d := Nat.mod_eq_of_lt (by omega)
  have unitVal : (1 : Fin n).val = 1 := by
    change 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  have iffD (x : Fin n) : x.val = d ↔ x = (d : Fin n) := by rw [Fin.ext_iff, val]
  have iffOne (x : Fin n) : x.val = 1 ↔ x = 1 := by rw [Fin.ext_iff, unitVal]
  let iso : cycleGraph n ≃g Circulant n {d} := {
    toEquiv := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
    map_rel_iff' := by
      intro x y
      change (f x ≠ f y ∧ ((f x-f y).val ∈ ({d} : Finset ℕ) ∨ (f y-f x).val ∈ ({d} : Finset ℕ))) ↔ _
      rw [cycleGraph_adj']
      simp only [Finset.mem_singleton, iffD, iffOne]
      have eq1 (x y : Fin n) : f x - f y = (d : Fin n) ↔ x-y = 1 := by
        change (d : Fin n)*x - (d : Fin n)*y = _ ↔ _
        rw [← mul_sub]
        simpa [f] using (show f (x-y) = f 1 ↔ x-y = 1 from hi.eq_iff)
      rw [eq1,eq1,hi.ne_iff]
      constructor
      · exact And.right
      · intro h
        refine ⟨?_,h⟩
        rintro rfl
        have : (0 : Fin n) = 1 := by simpa using h
        have := congrArg Fin.val this
        simp_all }
  exact relabel iso (cycle_graph_ham (by omega))

end TwoHams
end

/- FoldedBlock -/
section
open SimpleGraph

namespace TwoHams

def blockStep (k a b : ℕ) : Prop :=
  a+2 = b ∨ (a+1 = b ∧ (a = 0 ∨ b+1 = k))

def blockGraph (k : ℕ) : SimpleGraph (Fin k) where
  Adj a b := blockStep k a.val b.val ∨ blockStep k b.val a.val
  symm.symm _ _ := Or.symm
  loopless := ⟨fun a h => by simp [blockStep] at h⟩

private def foldIndex {k : ℕ} (i : Fin k) : Fin k :=
  ⟨if 2*i.val < k then 2*i.val else 2*k-1-2*i.val, by
    have := i.isLt
    split <;> omega⟩

private theorem fold_injective {k : ℕ} : Function.Injective (@foldIndex k) := by
  intro i j e
  have h := congrArg Fin.val e
  dsimp only [foldIndex] at h
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  split at h <;> split at h <;> omega

noncomputable def blockIso (k : ℕ) (hk : 3 ≤ k) : cycleGraph k ≃g blockGraph k where
  toEquiv := Equiv.ofBijective foldIndex (Finite.injective_iff_bijective.mp fold_injective)
  map_rel_iff' := by
    let : NeZero k := ⟨by omega⟩
    intro i j
    change (blockStep k (foldIndex i).val (foldIndex j).val ∨
      blockStep k (foldIndex j).val (foldIndex i).val) ↔ _
    rw [cycleGraph_adj']
    have hi := i.isLt
    have hj := j.isLt
    simp only [foldIndex,blockStep]
    rcases lt_trichotomy i j with h | rfl | h
    · rw [Fin.coe_sub_iff_lt.mpr h,Fin.coe_sub_iff_le.mpr h.le]
      have : i.val < j.val := h
      split_ifs <;> omega
    · simp
    · rw [Fin.coe_sub_iff_le.mpr h.le,Fin.coe_sub_iff_lt.mpr h]
      have : j.val < i.val := h
      split_ifs <;> omega

theorem folded_block_cycle (k : ℕ) (hk : 3 ≤ k) : Realizes (blockGraph k) {k} := by
  obtain ⟨a,rfl⟩ : ∃ a, k = a+3 := ⟨k-3,by omega⟩
  let n := a+3
  have sh : 0 < 1 ∧ 2*1 < n := by dsimp [n]; omega
  have one := single_ham sh (Nat.coprime_one_left n)
  have eq : Circulant n {1} = cycleGraph n := by
    ext i j
    change (i ≠ j ∧ ((i-j).val ∈ ({1} : Finset ℕ) ∨ (j-i).val ∈ ({1} : Finset ℕ))) ↔ _
    rw [cycleGraph_adj']
    simp only [Finset.mem_singleton]
    constructor
    · exact And.right
    · intro h
      exact ⟨fun e => by subst j; simp at h,h⟩
  rw [eq] at one
  exact relabel (blockIso n hk) one

end TwoHams
end

/- EmbeddedCycles -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

theorem realizes_map {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (f : V ↪ W) {G : SimpleGraph V} {m : Multiset ℕ} (h : Realizes G m) :
    Realizes (G.map f) m := by
  classical
  let hom := (Embedding.map f G).toHom
  let move (c : Cycle G) : Cycle (G.map f) :=
    ⟨f c.base,c.walk.map hom,c.isCycle.map f.injective⟩
  have edge (c : Cycle G) (e : Sym2 V) :
      f.sym2Map e ∈ (move c).edges ↔ e ∈ c.edges := by
    change _ ∈ (c.walk.map hom).edges ↔ _
    rw [Walk.edges_map,List.mem_map]
    exact ⟨fun ⟨d,hd,eq⟩ => f.sym2Map.injective eq ▸ hd,fun he => ⟨_,he,rfl⟩⟩
  obtain ⟨C,dec,rfl⟩ := h
  refine ⟨C.map move,?_,?_⟩
  · intro e he
    have mem : e ∈ (G.map f).edgeSet := by
      apply mem_edgeFinset.mp
      convert he using 0
      congr!
    rw [edgeSet_map] at mem
    obtain ⟨d,hd,rfl⟩ := mem
    rw [Multiset.filter_map,Multiset.card_map]
    simpa only [Function.comp_def,edge] using dec d (mem_edgeFinset.mpr hd)
  · change Multiset.map _ (Multiset.map move C) = Multiset.map _ C
    rw [Multiset.map_map]
    exact congrArg (fun g => Multiset.map g C) (funext fun c => c.walk.length_map hom)

end TwoHams
end

/- TileCycles -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

variable {n : ℕ} [NeZero n]

private def tileVertex (z : Tile) (i : Fin z.2) : Fin n := ↑(z.1+i.val)

private theorem tile_val {z : Tile} (room : z.1+z.2 ≤ n) (i : Fin z.2) :
    (tileVertex z i : Fin n).val = z.1+i.val :=
  Nat.mod_eq_of_lt (by have := i.isLt; omega)

private def embedding (z : Tile) (room : z.1+z.2 ≤ n) : Fin z.2 ↪ Fin n where
  toFun := tileVertex z
  inj' i j h := by
    have eq := congrArg Fin.val h
    rw [tile_val room,tile_val room] at eq
    exact Fin.ext (Nat.add_left_cancel eq)

private def tileGraph (n : ℕ) [NeZero n] (z : Tile) := (blockGraph z.2).map (tileVertex (n := n) z)

def Tile.uses (z : Tile) (p d : ℕ) : Prop :=
  z.contains p ∧ ((d = 1 ∧ (p = z.1 ∨ p+2 = z.1+z.2)) ∨ (d = 2 ∧ p+2 < z.1+z.2))

private theorem tile_edges {z : Tile} (sz : 3 ≤ z.2) (room : z.1+z.2 ≤ n) (e : Sym2 (Fin n)) :
    e ∈ (tileGraph n z).edgeSet ↔ ∃ p d, e = stepEdge p d ∧ z.uses p.val d := by
  let f := embedding z room
  change e ∈ ((blockGraph z.2).map f).edgeSet ↔ _
  rw [edgeSet_map,Set.mem_image]
  have v (i : Fin z.2) : (f i).val = z.1+i.val := tile_val room i
  have next (i j : Fin z.2) (d : ℕ) (eq : i.val+d = j.val) :
      s(f i,f j) = stepEdge (f i) d := by
    change s(tileVertex z i,tileVertex z j) = s(tileVertex z i,tileVertex z i + (d : Fin n))
    unfold tileVertex
    rw [← eq,← Nat.add_assoc,Nat.cast_add (z.1+i.val) d]
  have forward (i j : Fin z.2) (h : blockStep z.2 i.val j.val) :
      ∃ p d, s(f i,f j) = stepEdge p d ∧ z.uses p.val d := by
    have ii := i.isLt
    have jj := j.isLt
    rcases h with eq|⟨eq,ends⟩
    · refine ⟨f i,2,next i j 2 eq,?_,Or.inr ⟨rfl,?_⟩⟩
      · change z.1 ≤ (f i).val ∧ (f i).val < z.1+z.2
        rw [v]; omega
      · rw [v]; omega
    · refine ⟨f i,1,next i j 1 eq,?_,Or.inl ⟨rfl,?_⟩⟩
      · change z.1 ≤ (f i).val ∧ (f i).val < z.1+z.2
        rw [v]; omega
      · rw [v]; omega
  constructor
  · rintro ⟨u,hu,rfl⟩
    induction u using Sym2.ind with
    | h i j =>
      change blockStep z.2 i.val j.val ∨ blockStep z.2 j.val i.val at hu
      change ∃ p d, s(f i,f j) = stepEdge p d ∧ _
      rcases hu with h|h
      · exact forward i j h
      · rw [Sym2.eq_swap]; exact forward j i h
  · rintro ⟨p,d,rfl,⟨⟨lo,hi⟩,use⟩⟩
    let i : Fin z.2 := ⟨p.val-z.1,by omega⟩
    have bound : i.val+d < z.2 := by dsimp [i]; rcases use with ⟨rfl,h⟩|⟨rfl,h⟩ <;> omega
    let j : Fin z.2 := ⟨i.val+d,bound⟩
    have eq : f i = p := Fin.ext (by rw [v]; dsimp [i]; omega)
    refine ⟨s(i,j),?_,(next i j d rfl).trans (by rw [eq])⟩
    change blockStep z.2 i.val j.val ∨ _
    left
    dsimp [blockStep,j,i]
    rcases use with ⟨rfl,h⟩|⟨rfl,h⟩ <;> omega

theorem tile_cycles (hn : 5 ≤ n) (T : Tiling n) :
    ∃ G : SimpleGraph (Fin n), Realizes G (T.tiles.val.map Prod.snd) ∧
      ∀ e, e ∈ G.edgeSet ↔ ∃ z ∈ T.tiles, ∃ p d, e = stepEdge p d ∧ z.uses p.val d := by
  classical
  have general (B : Finset Tile) (sub : B ⊆ T.tiles) :
      ∃ G : SimpleGraph (Fin n), Realizes G (B.val.map Prod.snd) ∧
        ∀ e, e ∈ G.edgeSet ↔ ∃ z ∈ B, ∃ p d, e = stepEdge p d ∧ z.uses p.val d := by
    induction B using Finset.induction_on with
    | empty =>
      refine ⟨⊥,⟨0,?_,rfl⟩,by simp⟩
      intro e he
      simp at he
    | @insert z B fresh ih =>
      have hz := sub (Finset.mem_insert_self ..)
      obtain ⟨sz,room⟩ := T.bounds z hz
      obtain ⟨G,real,edges⟩ := ih (fun _ h => sub (Finset.mem_insert_of_mem h))
      let H := tileGraph n z
      have hreal : Realizes H {z.2} := realizes_map (embedding z room) (folded_block_cycle z.2 sz)
      have hmem (e) : e ∈ H.edgeSet ↔ _ := tile_edges sz room e
      have separate (e) (he : e ∈ H.edgeSet) (ge : e ∈ G.edgeSet) : False := by
        obtain ⟨p,d,eq,inside,use⟩ := (hmem _).mp he
        obtain ⟨w,hw,q,b,eq',inside',use'⟩ := (edges _).mp ge
        have short (d : ℕ) (h : d = 1 ∨ d = 2) : 0 < d ∧ 2*d < n := by omega
        have pe := (step_unique (short d (by tauto)) (short b (by tauto)) (eq.symm.trans eq')).1
        subst q
        have wz := (T.cover _ p.isLt).unique (show w ∈ T.tiles ∧ w.contains p.val from ⟨sub (Finset.mem_insert_of_mem hw),inside'⟩) ⟨hz,inside⟩
        exact fresh (wz ▸ hw)
      refine ⟨H ⊔ G,?_,?_⟩
      · rw [Finset.insert_val_of_notMem fresh,Multiset.map_cons,← Multiset.singleton_add]
        apply join le_sup_left le_sup_right _ hreal real
        intro e he
        rw [edgeSet_sup] at he
        change e ∈ H.edgeSet ∨ e ∈ G.edgeSet at he
        exact ⟨fun hg hh => separate _ hh hg,he.resolve_left⟩
      · intro e
        rw [edgeSet_sup]
        change (e ∈ H.edgeSet ∨ e ∈ G.edgeSet) ↔ _
        rw [hmem,edges]
        simp only [Finset.mem_insert]
        grind
  exact general _ Finset.Subset.rfl

end TwoHams
end

/- BoundaryHamilton -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

theorem boundary_hamilton {n : ℕ} [NeZero n] (hn : 5 ≤ n) (cut : Fin n → Prop)
    (apart : ∀ p, cut p → ¬ cut (p+1) ∧ ¬ cut (p+1+1)) :
    ∃ G : SimpleGraph (Fin n), Realizes G {n} ∧ ∀ e, e ∈ G.edgeSet ↔
      (∃ p, e = stepEdge p 1 ∧ ¬ cut p ∧ ¬ cut (p+1+1)) ∨
      (∃ p, e = stepEdge p 2 ∧ (cut (p+1) ∨ cut (p+1+1))) := by
  classical
  let f (p : Fin n) := if cut p then p-1 else if cut (p+1) then p+1 else p
  have invol : Function.Involutive f := by
    intro p
    by_cases c : cut p
    · have prev : ¬ cut (p-1) := fun h => (apart _ h).1 (by simpa using c)
      simp [f,c,prev]
    · by_cases s : cut (p+1) <;> simp [f,c,s]
  let F := invol.toPerm f
  let J := Circulant n {1}
  let G := J.map F
  have sh : Short n {1} := by
    intro d hd
    obtain rfl := Finset.mem_singleton.mp hd
    omega
  have edge (p : Fin n) : F.toEmbedding.sym2Map (stepEdge p 1) =
      if cut p then stepEdge (p-1) 2 else if cut (p+1+1) then stepEdge p 2 else stepEdge p 1 := by
    change s(f p,f (p+1)) = _
    have left (p : Fin n) : p-1+2 = p+1 := by rw [← one_add_one_eq_two,← add_assoc,sub_add_cancel]
    have right (p : Fin n) : p+1+1 = p+2 := by rw [add_assoc,one_add_one_eq_two]
    by_cases c : cut p
    · obtain ⟨s,t⟩ := apart _ c
      simp [f,stepEdge,c,s,t,left]
    · by_cases s : cut (p+1)
      · have t := (apart _ s).1
        simp [f,stepEdge,c,s,t]
      · by_cases t : cut (p+1+1)
        · simp [f,stepEdge,c,s,t]
          exact Or.inl (right p)
        · simp [f,stepEdge,c,s,t]
  refine ⟨G,relabel (Iso.map F J) (single_ham (by omega : 0 < 1 ∧ 2*1 < n) (Nat.coprime_one_left n)),?_⟩
  intro e
  change e ∈ (J.map F.toEmbedding).edgeSet ↔ _
  rw [edgeSet_map,Set.mem_image]
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨d,hd,p,rfl⟩ := (circulant_edge_iff sh _).mp hu
    obtain rfl := Finset.mem_singleton.mp hd
    rw [edge]
    split_ifs with c t
    · exact Or.inr ⟨p-1,rfl,Or.inl (by simpa using c)⟩
    · exact Or.inr ⟨p,rfl,Or.inr t⟩
    · exact Or.inl ⟨p,rfl,c,t⟩
  · have source (p : Fin n) : stepEdge p 1 ∈ J.edgeSet :=
      (circulant_edge_iff sh _).mpr ⟨1,by simp,p,rfl⟩
    rintro (⟨p,rfl,c,t⟩ | ⟨p,rfl,s|t⟩)
    · exact ⟨_,source p,by simp [edge,c,t]⟩
    · exact ⟨_,source (p+1),by simp [edge,s]⟩
    · have c : ¬ cut p := fun h => (apart _ h).2 t
      exact ⟨_,source p,by simp [edge,c,t]⟩

end TwoHams
end

/- SizeTwo -/
section
open SimpleGraph

namespace TwoHams

theorem size_two {n : ℕ} [NeZero n] (hn : 5 ≤ n) (m : Multiset ℕ)
    (bounds : ∀ k ∈ m, 3 ≤ k ∧ k ≤ n) (total : m.sum = n) :
    Realizes (Circulant n (jumps 2)) (m+{n}) := by
  classical
  obtain ⟨B,lengths,bb,bc⟩ := lay_blocks m (fun k h => (bounds k h).1) 0
  let T : Tiling n := {
    tiles := B
    bounds z h := by simpa only [Nat.zero_add,total] using (bb z h).2
    cover p hp := bc p (Nat.zero_le _) (by simpa only [Nat.zero_add,total] using hp) }
  obtain ⟨G,gr,ge⟩ := tile_cycles hn T
  obtain ⟨H,hr,he⟩ := boundary_hamilton hn T.cut (T.apart (by omega))
  let F (p : Fin n) (d : ℕ) := (d = 1 ∧ (T.cut p ∨ T.cut (p+1+1))) ∨
    (d = 2 ∧ ¬ T.cut (p+1) ∧ ¬ T.cut (p+1+1))
  have test {z : Tile} (hz : z ∈ T.tiles) (p : Fin n) (hp : z.contains p.val) (d) :
      z.uses p.val d ↔ F p d := by
    dsimp only [F,Tile.uses]
    rw [T.cut_iff hz hp,T.cut_next (by omega) hz hp,T.cut_two (by omega) hz hp]
    have := hp.2
    grind
  have gf (e) : e ∈ G.edgeSet ↔ ∃ p d, e = stepEdge p d ∧ F p d := by
    rw [ge]
    constructor
    · rintro ⟨z,hz,p,d,rfl,h⟩
      exact ⟨p,d,rfl,(test hz p h.1 d).mp h⟩
    · rintro ⟨p,d,rfl,h⟩
      obtain ⟨z,⟨hz,hp⟩,_⟩ := T.cover _ p.isLt
      exact ⟨z,hz,p,d,rfl,(test hz p hp d).mpr h⟩
  let S : Finset ℕ := {1,2}
  have hS : jumps 2 = S := by decide
  rw [hS]
  have short : Short n S := by
    intro d hd
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hd
    omega
  have fd (p d) (h : F p d) : d ∈ S := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton]
    dsimp only [F] at h
    tauto
  have decideH (p : Fin n) (d : ℕ) (hd : d ∈ S) :
      stepEdge p d ∈ H.edgeSet ↔ ¬ F p d := by
    rw [he]
    constructor
    · rintro (⟨q,eq,c,t⟩|⟨q,eq,h⟩)
      · obtain ⟨rfl,rfl⟩ := step_unique (short d hd) (short 1 (by decide)) eq
        simp [F,c,t]
      · obtain ⟨rfl,rfl⟩ := step_unique (short d hd) (short 2 (by decide)) eq
        dsimp only [F]
        tauto
    · intro h
      simp only [S,Finset.mem_insert,Finset.mem_singleton] at hd
      rcases hd with rfl|rfl
      · exact Or.inl ⟨p,rfl,fun c => h (Or.inl ⟨rfl,Or.inl c⟩),fun c => h (Or.inl ⟨rfl,Or.inr c⟩)⟩
      · refine Or.inr ⟨p,rfl,?_⟩
        by_contra! no
        exact h (Or.inr ⟨rfl,no⟩)
  have gl : G ≤ Circulant n S := edgeSet_subset_edgeSet.mp fun e eg => by
    obtain ⟨p,d,rfl,h⟩ := (gf e).mp eg
    exact (circulant_edge_iff short _).mpr ⟨d,fd p d h,p,rfl⟩
  have hl : H ≤ Circulant n S := edgeSet_subset_edgeSet.mp fun e eh => by
    rcases (he e).mp eh with ⟨p,rfl,_⟩|⟨p,rfl,_⟩
    · exact (circulant_edge_iff short _).mpr ⟨1,by decide,p,rfl⟩
    · exact (circulant_edge_iff short _).mpr ⟨2,by decide,p,rfl⟩
  apply join gl hl _ (lengths ▸ gr) hr
  intro e ee
  obtain ⟨d,hd,p,rfl⟩ := (circulant_edge_iff short _).mp ee
  rw [decideH p d hd,gf]
  apply not_congr
  constructor
  · exact fun h => ⟨p,d,rfl,h⟩
  · rintro ⟨q,b,eq,h⟩
    obtain ⟨rfl,rfl⟩ := step_unique (short d hd) (short b (fd q b h)) eq
    exact h

end TwoHams
end

/- EvenReduction -/
section
open SimpleGraph
namespace TwoHams

def SmallEven (n : ℕ) [NeZero n] : Prop :=
  ∀ (w x y z l : ℕ) (E : Multiset ℕ), 3 ≤ w ∧ w ≤ 8 → 2*w+1 ≤ n → (w=7 → 20 ≤ n) →
    (l=0 ∨ w=3 ∧ l=1) → E.card ≤ 1 → (∀ k∈E, 6 ≤ k ∧ k<n) →
    (w=5 → E=0 → x%10≠5 ∨ y≠0 ∨ 2≤z) → (smallList n x y z l E).sum=w*n →
    Realizes (Circulant n (jumps w)) (smallList n x y z l E)

def WidthFiveException (n w x y z : ℕ) (E : Multiset ℕ) : Prop :=
  w=5 ∧ E=0 ∧ y=0 ∧ z=1 ∧ n%6=4 ∧ 3*x+5=5*n

structure EvenConstructions (n : ℕ) [NeZero n] : Prop where
  triangles (x h : ℕ) : 2 ≤ h → 3*x+h*n=n.choose 2 - n/2 → MatchedRealizes n (rep x 3+rep h n)
  tail (w h : ℕ) : 2 ≤ w → w ≤ 3 → 1 ≤ h → w+h=n/2-1 → ExtendsCirculant n w (rep h n)
  mixed (w t q r h : ℕ) : 4 ≤ w → w ≤ 8 → 2 ≤ h → w+3*t+4*q+5*r+h=n/2-1 →
    (r=0 ∧ w ≤ 7 ∨ t=0 ∧ q=0) → ¬ (n=26 ∧ w=7 ∧ t=1 ∧ h=2) →
    ExtendsCirculant n w (bulk n t q r h)

theorem partition_budget {n : ℕ} {a : Multiset ℕ} (even : Even n) (hn : 0 < n)
    (total : a.sum=n.choose 2 - n/2) (s : Partition n a) :
    s.w+3*s.t+4*s.q+5*s.r+s.h=n/2-1 := by
  have eq := congrArg Multiset.sum s.split
  simp only [Multiset.sum_add, s.sum_small, bulk, sum_parts, rep, Multiset.sum_replicate,
    smul_eq_mul, total, even_edge_budget even] at eq
  apply Nat.eq_of_mul_eq_mul_right hn
  nlinarith only [eq]

theorem matched_of_even_constructions {n : ℕ} [NeZero n] (even : Even n) (hn : 16 ≤ n)
    (sm : SmallEven n)
    (five : ∀ x b, n%6=4 → 3*x+5=5*n → ExtendsCirculant n 5 b → MatchedRealizes n ((rep x 3+{5})+b))
    (special : n=26 → ∀ x y z E, z≤2 → E.card≤1 → (∀ k∈E, 6≤k ∧ k<n) →
      (smallList n x y z 0 E).sum=7*n → MatchedRealizes n (smallList n x y z 0 E + bulk n 1 0 0 2))
    (build : EvenConstructions n) (a : Multiset ℕ)
    (bounds : ∀ x ∈ a, 3 ≤ x ∧ x ≤ n) (total : a.sum = n.choose 2 - n/2)
    (hams : 2 ≤ a.count n) (anc : Ancestor n a) : MatchedRealizes n a := by
  by_cases pure : ∃ x d, a = rep x 3 + rep d n
  · obtain ⟨x,d,rfl⟩ := pure
    apply build.triangles
    · simpa [rep, Multiset.count_replicate, show 3 ≠ n by omega] using hams
    · simpa [rep, Nat.mul_comm] using total
  obtain ⟨s⟩ := msLemma_even even (by omega) bounds total hams anc pure
  have he : ∀ k ∈ middle n a, 6 ≤ k ∧ k < n := fun _ hk => (Multiset.mem_filter.mp hk).2
  have budget := partition_budget even (by omega) total s
  have wr := s.widths
  have wt := s.sum_small
  by_cases tiny : s.w ≤ 3
  · obtain ⟨t,q,r,hh,ll⟩ := s.tiny tiny
    have tail := build.tail s.w s.h wr.1 tiny hh (by omega)
    rw [s.split]
    simp only [bulk,t,q,r,Nat.zero_mul,parts,rep,Multiset.replicate_zero,zero_add]
    apply tail.join_small
    by_cases two : s.w=2
    · have l := s.two two
      simp only [two,l,smallList,rep,Multiset.replicate_one] at wt ⊢
      apply size_two (by omega)
      · intro k hk
        simp only [parts,rep,Multiset.mem_add,Multiset.mem_replicate] at hk
        grind
      · simp only [Multiset.sum_add,Multiset.sum_singleton] at wt ⊢
        omega
    · have three : s.w=3 := by omega
      rw [three] at wt ⊢
      rcases (show s.l=0 ∨ s.l=1 by omega) with l|l <;> rw [l] at wt ⊢
      · exact sm 3 _ _ _ 0 _ (by decide) (by omega) (by omega) (.inl rfl) anc.1 he (by omega) wt
      · exact sm 3 _ _ _ 1 _ (by decide) (by omega) (by omega) (.inr ⟨rfl,rfl⟩) anc.1 he (by omega) wt
  have large : 4 ≤ s.w := by omega
  obtain ⟨hh,l⟩ := s.large large
  have types : s.r=0 ∧ s.w ≤ 7 ∨ s.t=0 ∧ s.q=0 := by
    by_cases few : a.count 5 ≤ 2
    · exact Or.inl ⟨s.types.1 few,s.few_width few⟩
    · exact Or.inr (s.types.2 few)
  by_cases bad26 : n=26 ∧ s.w=7 ∧ s.t=1 ∧ s.h=2
  · obtain ⟨hn26,w7,t1,h2⟩ := bad26
    subst n
    have q0 : s.q=0 := by omega
    have r0 : s.r=0 := by omega
    have few : a.count 5 ≤ 2 := by by_contra! h; have := s.types.2 (by omega); omega
    have count := congrArg (Multiset.count 5) s.split
    simp only [smallList,bulk,parts,rep,Multiset.count_add,Multiset.count_replicate,
      ↓reduceIte] at count
    have special := special rfl s.x s.y s.z (middle 26 a)
      (by omega) anc.1 he (by simpa [w7,l] using wt)
    rw [s.split,l,t1,h2,q0,r0]
    exact special
  have bulkPart := build.mixed _ _ _ _ _ large wr.2 hh budget types bad26
  by_cases bad5 : WidthFiveException n s.w s.x s.y s.z (middle n a)
  · obtain ⟨w5,empty,y0,z1,mod,weight⟩ := bad5
    rw [w5] at bulkPart
    rw [s.split,l,empty,y0,z1]
    simpa [smallList,parts,rep] using five _ _ mod weight bulkPart
  rw [s.split,l]
  apply bulkPart.join_small
  rw [l] at wt
  apply sm _ _ _ _ 0 _ ⟨by omega,wr.2⟩ (by omega) (by omega) (.inl rfl) anc.1 he _ wt
  intro hw empty
  by_contra! h
  have nontri := s.exception hw
  simp only [empty, Multiset.sum_zero, add_zero] at nontri
  simp only [smallList,rep,Multiset.sum_add,sum_parts,Multiset.sum_replicate,smul_eq_mul,
    empty,Nat.zero_mul,add_zero,hw] at wt
  exact bad5 ⟨hw,empty,by omega,by omega,by omega,by omega⟩

end TwoHams
end

namespace TwoHams
open SimpleGraph AlspachConjecture
variable {V : Type*} {G : SimpleGraph V}
theorem cover_matching {f₁ f₂ : Fintype V} {d₁ d₂ : DecidableEq V}
    {r₁ r₂ : DecidableRel G.Adj} {C : Multiset (Cycle G)}
    (h : @IsCycleDecomposition V f₁ d₁ G r₁ C) : @IsCycleDecomposition V f₂ d₂ G r₂ C := by
  have hf : f₂ = f₁ := Subsingleton.elim _ _
  have hd : d₂ = d₁ := Subsingleton.elim _ _
  have hr : r₂ = r₁ := Subsingleton.elim _ _
  subst f₂ d₂ r₂
  exact h
end TwoHams

open SimpleGraph AlspachConjecture TwoHams
open scoped Classical

theorem stepH1 : OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1]
  intro n ev hn inst sm bulk pure five special a bounds total hams anc
  apply matched_of_even_constructions ev hn sm five (fun eq x y z E hz hc hb wt => by
    obtain ⟨J,hJ,C,cover,size⟩ := special eq x y z E hz hc hb wt
    refine ⟨J,hJ,C,cover_matching cover,?_⟩
    simpa only [TwoHams.smallList,TwoHams.bulk,parts,rep,Nat.one_mul,Nat.zero_mul] using size)
    _ a bounds total hams anc
  refine ⟨pure,?_,?_⟩
  · intro w h lo hi hh eq
    obtain ⟨J,hJ,sub,C,cover,size⟩ := bulk w 0 0 0 h ⟨lo,by omega⟩ (by omega)
      (Or.inl ⟨hi,rfl,rfl,rfl,hh⟩) (by omega)
    refine ⟨J,hJ,sub,C,cover_matching cover,?_⟩
    exact size.trans (by simp [rep])
  · intro w t q s h lo hi hh eq mode exc
    exact bulk w t q s h ⟨by omega,hi⟩ eq (.inr ⟨lo,hh,mode⟩) exc

end Isol1

namespace Isol2





/-! Even-order cycle decompositions. -/

/- Ancestor -/
section
namespace TwoHams

abbrev rep (k d : ℕ) := Multiset.replicate k d

def parts (x y z : ℕ) := rep x 3 + rep y 4 + rep z 5

def middle (n : ℕ) (a : Multiset ℕ) := a.filter fun x => 6 ≤ x ∧ x < n

def Ancestor (n : ℕ) (a : Multiset ℕ) : Prop :=
  (middle n a).card ≤ 1 ∧
  (3 ≤ a.count 5 → 2 * a.count 4 + 6 ≤ n) ∧
  (2 ≤ a.count 5 → 3 * a.count 3 + 10 ≤ n) ∧
  (1 ≤ a.count 4 → 1 ≤ a.count 5 → 3 * a.count 3 + 9 ≤ n) ∧
  (1 ≤ a.count 4 → ∀ x : ℕ, n ≤ x + 2 → x < n → a.count x = 0) ∧
  (1 ≤ a.count 5 → ∀ x : ℕ, n ≤ x + 4 → x < n → a.count x = 0)

@[simp] theorem sum_parts (x y z : ℕ) : (parts x y z).sum = 3*x + 4*y + 5*z := by
  simp [parts, rep, Nat.mul_comm]

end TwoHams
end

/- Selection -/
section
namespace TwoHams

structure Selection (w p q r d : ℕ) (few other : Prop) where
  i : ℕ
  j : ℕ
  k : ℕ
  l : ℕ
  t : ℕ
  u : ℕ
  v : ℕ
  h : ℕ
  p_eq : p = i+t
  q_eq : q = j+u
  r_eq : r = k+v
  d_eq : d = l+h
  size : ℕ
  width : size = w + 3*i + 4*j + 5*k + l
  range : 2 ≤ size ∧ size ≤ 8
  low : few → size ≤ 7
  tiny : size ≤ 3 → t = 0 ∧ u = 0 ∧ v = 0 ∧ 1 ≤ h ∧ l ≤ 1
  two : size = 2 → l = 1
  large : 4 ≤ size → 2 ≤ h ∧ l = 0
  types : (few → v = 0) ∧ (¬ few → t = 0 ∧ u = 0)
  exception : size = 5 → 0 < j ∨ 0 < k ∨ other

end TwoHams
end

/- MsLemma -/
section
namespace TwoHams

def smallList (n x y z l : ℕ) (E : Multiset ℕ) := parts x y z + E + rep l n

def bulk (n t q r h : ℕ) := parts (t*n) (q*n) (r*n) + rep h n

structure Partition (n : ℕ) (a : Multiset ℕ) where
  x : ℕ
  y : ℕ
  z : ℕ
  l : ℕ
  t : ℕ
  q : ℕ
  r : ℕ
  h : ℕ
  w : ℕ
  split : a = smallList n x y z l (middle n a) + bulk n t q r h
  sum_small : (smallList n x y z l (middle n a)).sum = w*n
  widths : 2 ≤ w ∧ w ≤ 8
  few_width : a.count 5 ≤ 2 → w ≤ 7
  tiny : w ≤ 3 → t = 0 ∧ q = 0 ∧ r = 0 ∧ 1 ≤ h ∧ l ≤ 1
  two : w = 2 → l = 1
  large : 4 ≤ w → 2 ≤ h ∧ l = 0
  types : (a.count 5 ≤ 2 → r = 0) ∧ (¬ a.count 5 ≤ 2 → t = 0 ∧ q = 0)
  exception : w = 5 → 0 < y + z + (middle n a).sum

end TwoHams
end

/- EvenPartition -/
section
namespace TwoHams

theorem even_edge_budget {n : ℕ} (even : Even n) :
    n.choose 2 - n/2 = n * (n/2-1) := by
  obtain ⟨k,rfl⟩ := even
  cases k with
  | zero => decide
  | succ k =>
    rw [Nat.choose_two_right]
    have h : k+1+(k+1) = 2*(k+1) := by omega
    rw [h, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    have e : 2*(k+1)-1 = 2*k+1 := by omega
    rw [e, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    simp only [Nat.add_sub_cancel]
    rw [Nat.mul_add,Nat.mul_one,Nat.add_sub_cancel]
    ring

end TwoHams
end

/- Circulant -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

def Circulant (n : ℕ) [NeZero n] (S : Finset ℕ) : SimpleGraph (Fin n) :=
  circulantGraph {d | d.val ∈ S}

open Classical in
def Realizes {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (m : Multiset ℕ) : Prop :=
  ∃ C : Multiset (Cycle G), IsCycleDecomposition G C ∧ lengths C = m

variable {V : Type*} {G H K : SimpleGraph V}

def liftCycle (h : G ≤ K) (c : Cycle G) : Cycle K :=
  ⟨c.base, c.walk.mapLe h, c.isCycle.map (by exact Function.injective_id)⟩

@[simp] theorem lift_edges (h : G ≤ K) (c : Cycle G) :
    (liftCycle h c).edges = c.edges := c.walk.edges_mapLe_eq_edges h

@[simp] theorem lift_length (h : G ≤ K) (c : Cycle G) :
    (liftCycle h c).length = c.length := c.walk.length_mapLe h

open Classical in
private theorem count_lift [DecidableEq V] (h : G ≤ K) (C : Multiset (Cycle G)) (e : Sym2 V) :
    ((C.map (liftCycle h)).filter fun c => e ∈ c.edges).card =
      (C.filter fun c => e ∈ c.edges).card := by
  induction C using Multiset.induction_on with
  | empty => simp
  | cons a s ih => by_cases he : e ∈ a.edges <;> simp [he, ih]

open Classical in
private theorem count_edges [Fintype V] [DecidableEq V] (C : Multiset (Cycle G)) (hc : IsCycleDecomposition G C)
    (e : Sym2 V) : (C.filter fun c => e ∈ c.edges).card = if e ∈ G.edgeSet then 1 else 0 := by
  split_ifs with he
  · exact hc e (mem_edgeFinset.mpr he)
  · suffices C.filter (fun c => e ∈ c.edges) = 0 by simp [this]
    apply Multiset.eq_zero_iff_forall_notMem.mpr
    intro c hc'
    exact he (c.walk.edges_subset_edgeSet (Multiset.mem_filter.mp hc').2)

theorem join [Fintype V] [DecidableEq V] {m r : Multiset ℕ} (hg : G ≤ K) (hh : H ≤ K)
    (partition : ∀ e ∈ K.edgeSet, e ∈ H.edgeSet ↔ e ∉ G.edgeSet)
    (a : Realizes G m) (b : Realizes H r) : Realizes K (m + r) := by
  classical
  obtain ⟨A, hA, rfl⟩ := a
  obtain ⟨B, hB, rfl⟩ := b
  refine ⟨A.map (liftCycle hg) + B.map (liftCycle hh), ?_, ?_⟩
  · intro e he
    rw [Multiset.filter_add, Multiset.card_add, count_lift, count_lift,
      count_edges A hA, count_edges B hB]
    have := partition e (mem_edgeFinset.mp he)
    split_ifs <;> tauto
  · simp [lengths, Multiset.map_map]

end TwoHams
end

/- SmallSpec -/
section
namespace TwoHams

def jumps (w : ℕ) : Finset ℕ :=
  if w = 5 ∨ w = 6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w

end TwoHams
end

/- MatchingCoordinates -/
section
namespace BHP
open SimpleGraph

end BHP
end

/- Relabel -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

def relabelCycle (f : G ≃g H) (c : Cycle G) : Cycle H :=
  ⟨f c.base, c.walk.map f.toHom, c.isCycle.map f.injective⟩

@[simp] theorem relabel_length (f : G ≃g H) (c : Cycle G) :
    (relabelCycle f c).length = c.length := c.walk.length_map _

theorem relabel_edges (f : G ≃g H) (c : Cycle G) (e : Sym2 V) :
    Sym2.map f e ∈ (relabelCycle f c).edges ↔ e ∈ c.edges := by
  change _ ∈ (c.walk.map f.toHom).edges ↔ _
  rw [Walk.edges_map, List.mem_map]
  exact ⟨fun ⟨d,hd,he⟩ => (Sym2.map.injective f.injective he) ▸ hd,
    fun h => ⟨e,h,rfl⟩⟩

theorem relabel [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (f : G ≃g H) {m : Multiset ℕ} (hm : Realizes G m) : Realizes H m := by
  classical
  obtain ⟨C,hC,rfl⟩ := hm
  refine ⟨C.map (relabelCycle f), ?_, ?_⟩
  · intro e he
    induction e using Sym2.ind with
    | h x y =>
      obtain ⟨u,rfl⟩ := f.surjective x
      obtain ⟨v,rfl⟩ := f.surjective y
      have hg : s(u,v) ∈ G.edgeFinset :=
        mem_edgeFinset.mpr (f.map_rel_iff.mp (mem_edgeFinset.mp he))
      change (Multiset.filter (fun c : Cycle H => Sym2.map f s(u,v) ∈ c.edges) _).card = 1
      rw [Multiset.filter_map, Multiset.card_map]
      simpa only [Function.comp_def, relabel_edges] using hC s(u,v) hg
  · simp [lengths, Multiset.map_map]

end TwoHams
end

/- EvenMatching -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

end TwoHams
end

/- EvenComplement -/
section
open SimpleGraph
namespace TwoHams

def MatchedRealizes (n : ℕ) (a : Multiset ℕ) : Prop :=
  ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
    Realizes (completeGraph (Fin n) \ J.spanningCoe) a

def ExtendsCirculant (n : ℕ) [NeZero n] (w : ℕ) (b : Multiset ℕ) : Prop :=
  ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
    Circulant n (jumps w) ≤ completeGraph (Fin n) \ J.spanningCoe ∧
    Realizes ((completeGraph (Fin n) \ J.spanningCoe) \ Circulant n (jumps w)) b

theorem ExtendsCirculant.join_small {n w : ℕ} [NeZero n] {a b : Multiset ℕ}
    (bulkPart : ExtendsCirculant n w b) (small : Realizes (Circulant n (jumps w)) a) :
    MatchedRealizes n (a+b) := by
  obtain ⟨J,hJ,sub,rest⟩ := bulkPart
  refine ⟨J,hJ,join sub sdiff_le ?_ small rest⟩
  intro e he
  induction e using Sym2.ind with
  | h x y => exact and_iff_right he

end TwoHams
end

/- CycleAssembly -/
section
namespace BHP
open SimpleGraph AlspachConjecture
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

def liftCycle (f : G →g H) (hf : Function.Injective f) (c : Cycle G) : Cycle H where
  base := f c.base
  walk := c.walk.map f
  isCycle := (Walk.isCycle_map_iff_of_injective hf).mpr c.isCycle

theorem change_decomposition_instances {f₁ f₂ : Fintype V} {d₁ d₂ : DecidableEq V}
    {r₁ r₂ : DecidableRel G.Adj} {C : Multiset (Cycle G)}
    (h : @IsCycleDecomposition V f₁ d₁ G r₁ C) : @IsCycleDecomposition V f₂ d₂ G r₂ C := by
  have hf : f₂ = f₁ := Subsingleton.elim _ _
  have hd : d₂ = d₁ := Subsingleton.elim _ _
  have hr : r₂ = r₁ := Subsingleton.elim _ _
  subst f₂ d₂ r₂
  exact h

end BHP
end

/- CycleRemoval -/
section
namespace BHP
open SimpleGraph AlspachConjecture

variable {V : Type*} {G : SimpleGraph V}

def cyclicVertex (c : Cycle G) {m : ℕ} (hm : c.length = m) : Fin m ↪ V where
  toFun i := c.walk.getVert i
  inj' := by
    intro i j h
    apply Fin.ext
    have hl : c.walk.length = m := hm
    apply c.isCycle.getVert_injOn' _ _ h <;> simp only [Set.mem_ofPred_eq] <;> omega

private theorem cyclic_succ (c : Cycle G) {m : ℕ} [NeZero m] (hm : c.length = m)
    (i : Fin m) :
    cyclicVertex c hm (i + 1) = c.walk.getVert (i.val+1) := by
  change c.walk.getVert ((i + 1 : Fin m).val) = _
  have hl : c.walk.length = m := hm
  have h3 := c.isCycle.three_le_length
  have hone : (1 : Fin m).val = 1 := Nat.mod_eq_of_lt (show 1 < m by omega)
  rw [Fin.val_add, hone]
  by_cases h : i.val + 1 < m
  · rw [Nat.mod_eq_of_lt h]
  · have hi : i.val+1 = m := by omega
    rw [hi, Nat.mod_self, ← hl, Walk.getVert_zero, Walk.getVert_length]

theorem cyclic_edges (c : Cycle G) {m : ℕ} [NeZero m] (hm : c.length = m) (e : Sym2 V) :
    e ∈ c.edges ↔ ∃ i : Fin m, s(cyclicVertex c hm i, cyclicVertex c hm (i+1)) = e := by
  induction e using Sym2.ind with
  | h u v =>
    change s(u,v) ∈ c.walk.edges ↔ _
    rw [Walk.mk_mem_edges_iff_exists]
    have hl : c.walk.length = m := hm
    constructor
    · rintro ⟨j,hj,he⟩
      exact ⟨⟨j,hl ▸ hj⟩,by rwa [cyclic_succ]⟩
    · rintro ⟨i,hi⟩
      exact ⟨i.val,hl ▸ i.isLt,by rwa [cyclic_succ] at hi⟩

end BHP
end

/- OrderedPolygon -/
section
namespace BHP
open SimpleGraph AlspachConjecture

theorem ordered_polygon {m : ℕ} [NeZero m] (hm : 3 ≤ m) {V : Type*} (f : Fin m ↪ V) :
    ∃ c : Cycle (completeGraph V), c.length = m ∧
      ∀ e, e ∈ c.edges ↔ ∃ i, s(f i,f (i+1)) = e := by
  obtain ⟨c,hl⟩ : ∃ c : Cycle (cycleGraph m), c.length = m := by
    obtain ⟨k,rfl⟩ : ∃ k, m = k+3 := ⟨m-3,by omega⟩
    exact ⟨⟨0,cycleGraph.cycle k,cycleGraph.isCycle_cycle⟩,cycleGraph.length_cycle⟩
  let q := Equiv.ofBijective (cyclicVertex c hl)
    (Finite.injective_iff_bijective.mp (cyclicVertex c hl).injective)
  let g : cycleGraph m →g completeGraph V := ⟨fun x => f (q.symm x),
    fun h => f.injective.ne (q.symm.injective.ne h.ne)⟩
  have hg : Function.Injective g := f.injective.comp q.symm.injective
  refine ⟨liftCycle g hg c,(Walk.length_map ..).trans hl,fun e => ?_⟩
  change e ∈ (c.walk.map g).edges ↔ _
  rw [Walk.edges_map,List.mem_map]
  have apply_q (i : Fin m) : g (cyclicVertex c hl i) = f i := by
    change f (q.symm (q i)) = f i
    simp
  constructor
  · rintro ⟨d,hd,rfl⟩
    obtain ⟨i,rfl⟩ := (cyclic_edges c hl d).mp hd
    exact ⟨i,by simp [apply_q]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,(cyclic_edges c hl _).mpr ⟨i,rfl⟩,by simp [apply_q]⟩

end BHP
end

/- StartRings -/
section
namespace BHP.StartRings
open SimpleGraph

abbrev V (d : ℕ) := Fin (2*d+2)

private def zig (d j : ℕ) : ℕ :=
  if j = 0 then 2*d+1 else if j % 2 = 0 then j/2 else if j = 1 then 0 else 2*d+1-j/2

private def shift (d i x : ℕ) : ℕ :=
  if x = 2*d+1 then x else if x+i < 2*d+1 then x+i else x+i-(2*d+1)

private theorem zig_lt {d j : ℕ} (hj : j < 2*d+2) : zig d j < 2*d+2 := by
  unfold zig
  split_ifs <;> omega

def vertex {d : ℕ} (i : Fin d) (j : V d) : V d :=
  ⟨shift d i (zig d j), by
    have h := zig_lt j.isLt
    have := i.isLt
    unfold shift
    split_ifs <;> omega⟩

theorem vertex_injective {d : ℕ} (i : Fin d) : Function.Injective (vertex i) := by
  intro j k eq
  have h := congrArg Fin.val eq
  change shift d i (zig d j) = shift d i (zig d k) at h
  have hj := zig_lt j.isLt
  have hk := zig_lt k.isLt
  have hi := i.isLt
  have eq' : zig d j = zig d k := by unfold shift at h; split_ifs at h <;> omega
  apply Fin.ext
  have := j.isLt
  have := k.isLt
  unfold zig at eq'
  split_ifs at eq' <;> omega

def color (d i x y : ℕ) : Prop :=
  (x = 2*d+1 ∧ (y = i ∨ y = i+d+1)) ∨
  (y = 2*d+1 ∧ (x = i ∨ x = i+d+1)) ∨
  (x < 2*d+1 ∧ y < 2*d+1 ∧
    (x+y = 2*i ∨ x+y = 2*i+1 ∨ x+y = 2*i+(2*d+1) ∨ x+y = 2*i+1+(2*d+1)))

theorem color_symm {d i x y} : color d i x y → color d i y x := by
  unfold color
  omega

private theorem succ_val {d : ℕ} (j : V d) :
    (j+1 : V d).val = if j.val+1 = 2*d+2 then 0 else j.val+1 := by
  rw [Fin.val_add]
  have h : (1 : V d).val = 1 := Nat.mod_eq_of_lt (show 1 < 2*d+2 by omega)
  rw [h]
  split_ifs with eq
  · rw [eq,Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by have := j.isLt; omega)

set_option maxHeartbeats 2000000 in
theorem vertex_color {d : ℕ} (i : Fin d) (j : V d) :
    color d i (vertex i j) (vertex i (j+1)) := by
  have hj := j.isLt
  have hi := i.isLt
  change color d i (shift d i (zig d j)) (shift d i (zig d (j+1 : V d).val))
  rw [succ_val]
  by_cases last : j.val+1 = 2*d+2
  · rw [if_pos last]
    have jodd : j.val % 2 = 1 := by omega
    simp only [zig,show j.val ≠ 0 by omega,if_false,jodd,show (1 : ℕ) ≠ 0 by decide,
      show j.val ≠ 1 by omega,if_true]
    unfold shift color
    split_ifs <;> omega
  · rw [if_neg last]
    by_cases zero : j.val = 0
    · rw [zero]
      simp only [zig,if_true,Nat.zero_add,show 1 % 2 = 1 by decide,one_ne_zero,if_false]
      unfold shift color
      split_ifs <;> norm_num at *
      omega
    · by_cases one : j.val = 1
      · rw [one]
        norm_num [zig,shift,color]
        split_ifs <;> omega
      · have mid (j : ℕ) (lo : 2 ≤ j) (hi : j < 2*d+2) : zig d j < 2*d+1 := by
          unfold zig
          split_ifs <;> omega
        have ha := mid j.val (by omega) hj
        have hb := mid (j.val+1) (by omega) (by omega)
        have sums : zig d j + zig d (j.val+1) = 2*d+1 ∨ zig d j + zig d (j.val+1) = 2*d+2 := by
          by_cases parity : j.val % 2 = 0
          · left
            have hn : (j.val+1)%2 ≠ 0 := by omega
            simp [zig,zero,parity,hn]
            omega
          · right
            have he : (j.val+1)%2 = 0 := by omega
            simp [zig,zero,one,parity,he]
            omega
        apply Or.inr
        apply Or.inr
        generalize zig d j.val = a at ha sums ⊢
        generalize zig d (j.val+1) = b at hb sums ⊢
        unfold shift
        split_ifs <;> omega

theorem unique_color {d : ℕ} {i j : Fin d} {x y : ℕ}
    (h : color d i x y) (h' : color d j x y) : i = j := by
  have := i.isLt
  have := j.isLt
  unfold color at *
  apply Fin.ext
  omega

def mate {d : ℕ} (x : V d) : V d :=
  ⟨if x.val = 2*d+1 then d else if x.val = d then 2*d+1 else 2*d-x.val, by
    have := x.isLt
    split_ifs <;> omega⟩

def matching (d : ℕ) : (completeGraph (V d)).Subgraph where
  verts := Set.univ
  Adj x y := y = mate x
  adj_sub := by
    intro x y eq
    subst y
    intro eq
    have h := congrArg Fin.val eq
    change x.val = (if x.val = 2*d+1 then d else if x.val = d then 2*d+1 else 2*d-x.val) at h
    have := x.isLt
    split_ifs at h <;> omega
  edge_vert := by simp
  symm := ⟨by
    intro x y eq
    subst y
    apply Fin.ext
    have := x.isLt
    dsimp [mate]
    split_ifs <;> omega⟩

theorem matching_perfect (d : ℕ) : (matching d).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  exact fun x => ⟨mate x,rfl,fun _ h => h⟩

theorem color_not_matched {d : ℕ} {i : Fin d} {x y : V d} (h : color d i x y) :
    ¬ (matching d).Adj x y := by
  rintro rfl
  have := i.isLt
  have := x.isLt
  unfold color at h
  dsimp [mate] at h
  split_ifs at h <;> omega

theorem ring_packing {d : ℕ} (hd : 1 ≤ d) :
    ∃ H : Fin d → Cycle (completeGraph (V d)),
      (∀ i, (H i).length = 2*d+2) ∧
      (∀ i e, e ∈ (H i).edges ↔ ∃ j : V d, s(vertex i j,vertex i (j+1)) = e) ∧
      (∀ i j, i ≠ j → List.Disjoint (H i).edges (H j).edges) ∧
      ∀ i (x y : V d), s(x,y) ∈ (H i).edges → ¬ (matching d).Adj x y := by
  classical
  choose H hl he using fun i : Fin d =>
    ordered_polygon (show 3 ≤ 2*d+2 by omega) ⟨vertex i,vertex_injective i⟩
  have col (i : Fin d) (x y : V d) (h : s(x,y) ∈ (H i).edges) : color d i x y := by
    obtain ⟨j,eq⟩ := (he i _).mp h
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact vertex_color i j
    · exact color_symm (vertex_color i j)
  refine ⟨H,hl,he,?_,fun i x y hm => color_not_matched (col i x y hm)⟩
  intro i j h e hi hj
  induction e using Sym2.ind with
  | h x y => exact h (unique_color (col i x y hi) (col j x y hj))

end BHP.StartRings
end

/- EvenAllHamilton -/
section
open SimpleGraph AlspachConjecture BHP.StartRings
open scoped Classical
namespace TwoHams

private theorem disjoint_cycles {n k l : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin k → Cycle G)
    (len : ∀ i, (c i).length = l)
    (unique : ∀ {i j e}, e ∈ (c i).edges → e ∈ (c j).edges → i=j)
    (edgeCount : G.edgeFinset.card = k*l) :
    ∃ C : Multiset (Cycle G), IsCycleDecomposition G C ∧
      lengths C = Multiset.replicate k l := by
  classical
  let edges (i : Fin k) := (c i).edges.toFinset
  have disj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint edges := by
    intro i _ j _ ne
    rw [Function.onFun, Finset.disjoint_left]
    exact fun e hi hj => ne (unique (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hj))
  have included : Finset.univ.biUnion edges ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp he
    exact mem_edgeFinset.mpr (Walk.edges_subset_edgeSet _ (List.mem_toFinset.mp hi))
  have size (i : Fin k) : (edges i).card = l := by
    dsimp only [edges]
    have nodup : (c i).edges.Nodup := (c i).isCycle.edges_nodup
    rw [List.toFinset_card_of_nodup nodup,
      SimpleGraph.Cycle.edges, Walk.length_edges]
    exact len i
  have unionSize : (Finset.univ.biUnion edges).card = k*l := by
    rw [Finset.card_biUnion disj]
    simp [size]
  have allEdges := Finset.eq_of_subset_of_card_le included (by rw [unionSize,edgeCount])
  refine ⟨(Finset.univ : Finset (Fin k)).val.map c, ?_, ?_⟩
  · intro e he
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp (allEdges.symm ▸ he : e ∈ Finset.univ.biUnion edges)
    have hit := List.mem_toFinset.mp hi
    rw [Multiset.filter_map,Multiset.card_map,Multiset.card_eq_one]
    refine ⟨i,?_⟩
    rw [Multiset.Nodup.ext (Multiset.Nodup.filter _ Finset.univ.nodup) (Multiset.nodup_singleton _)]
    intro j
    simp only [Multiset.mem_filter,Finset.mem_val,Finset.mem_univ,true_and,
      Multiset.mem_singleton,Function.comp]
    exact ⟨fun hj => unique hj hit, fun hj => hj ▸ hit⟩
  · rw [lengths,Multiset.map_map]
    have eq : (SimpleGraph.Cycle.length ∘ c) = fun _ => l := funext len
    rw [eq,Multiset.map_const']
    simp

private theorem complement_card (k : Nat) (I : (completeGraph (Fin (2*k+2))).Subgraph)
    (hI : I.IsPerfectMatching) :
    (completeGraph (Fin (2*k+2)) \ I.spanningCoe).edgeFinset.card = k*(2*k+2) := by
  classical
  let D := completeGraph (Fin (2*k+2)) \ I.spanningCoe
  have graph : D = I.spanningCoeᶜ := top_sdiff
  have eqE : D.edgeFinset = I.spanningCoeᶜ.edgeFinset := by
    ext e
    simp only [mem_edgeFinset]
    rw [graph]
  change D.edgeFinset.card = _
  rw [eqE]
  have deg (v : Fin (2*k+2)) : I.spanningCoeᶜ.degree v = 2*k := by
    rw [degree_compl,Subgraph.degree_spanningCoe,Subgraph.isPerfectMatching_iff_forall_degree.mp hI v,
      Fintype.card_fin]
    omega
  have sum := I.spanningCoeᶜ.sum_degrees_eq_twice_card_edges
  simp only [deg,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  change (2*k+2)*(2*k) = 2*I.spanningCoeᶜ.edgeFinset.card at sum
  rw [show (2*k+2)*(2*k) = 2*(k*(2*k+2)) by ac_rfl] at sum
  omega

theorem all_hamilton_even {n : ℕ} (even : Even n) (hn : 4 ≤ n) :
    ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
      Realizes (completeGraph (Fin n) \ J.spanningCoe) (Multiset.replicate (n/2-1) n) := by
  classical
  obtain ⟨k,hk⟩ := even
  let d := k-1
  have eq : n=2*d+2 := by dsimp [d]; omega
  rw [eq]
  obtain ⟨C,hl,_,disjoint,avoid⟩ := ring_packing (by dsimp [d]; omega : 1≤d)
  let J := matching d
  let G := completeGraph (V d) \ J.spanningCoe
  have incl (i) (e) (mem : e ∈ (C i).edges) : e ∈ G.edgeSet := by
    induction e using Sym2.ind with
    | h x y => exact ⟨(C i).walk.edges_subset_edgeSet mem,avoid i x y mem⟩
  let H (i : Fin d) : Cycle G :=
    ⟨(C i).base,(C i).walk.transfer G (incl i),(C i).isCycle.transfer _⟩
  have edges (i) : (H i).edges = (C i).edges := Walk.edges_transfer ..
  have size (i) : (H i).length = 2*d+2 := (Walk.length_transfer ..).trans (hl i)
  obtain ⟨F,hF,sz⟩ := disjoint_cycles G H size (fun {i j e} hi hj => by
    by_contra h
    exact disjoint i j h (edges i ▸ hi) (edges j ▸ hj)) (by
      convert complement_card d J (matching_perfect d) using 2; congr!)
  refine ⟨J,matching_perfect d,F,?_,?_⟩
  · exact BHP.change_decomposition_instances hF
  · simpa only [show (2*d+2)/2-1=d by omega] using sz

end TwoHams
end

/- BlockLayout -/
section
namespace TwoHams

abbrev Tile := ℕ × ℕ

def Tile.contains (z : Tile) (p : ℕ) : Prop := z.1 ≤ p ∧ p < z.1+z.2

theorem lay_blocks (m : Multiset ℕ) (lo : ∀ k ∈ m, 3 ≤ k) (b : ℕ) :
    ∃ B : Finset Tile, B.val.map Prod.snd = m ∧
      (∀ z ∈ B, b ≤ z.1 ∧ 3 ≤ z.2 ∧ z.1+z.2 ≤ b+m.sum) ∧
      ∀ p, b ≤ p → p < b+m.sum → ∃! z, z ∈ B ∧ z.contains p := by
  induction m using Multiset.induction_on generalizing b with
  | empty => exact ⟨∅,rfl,by simp,by simp⟩
  | cons k m ih =>
    have hk := lo k (Multiset.mem_cons_self ..)
    obtain ⟨B, lengths, bounds, cover⟩ :=
      ih (fun j hj => lo j (Multiset.mem_cons_of_mem hj)) (b+k)
    have fresh : (b,k) ∉ B := fun h => by have := (bounds _ h).1; dsimp at this; omega
    refine ⟨insert (b,k) B,?_,?_,?_⟩
    · rw [Finset.insert_val_of_notMem fresh,Multiset.map_cons,lengths]
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl|hz
      · simp [hk]
      · obtain ⟨a,c,d⟩ := bounds z hz
        simp only [Multiset.sum_cons]
        omega
    · intro p hp hp'
      simp only [Multiset.sum_cons] at hp'
      by_cases lt : p < b+k
      · refine ⟨(b,k),⟨Finset.mem_insert_self ..,hp,lt⟩,?_⟩
        rintro z ⟨hz,inside⟩
        rcases Finset.mem_insert.mp hz with h|hz
        · exact h
        · have := (bounds z hz).1
          have := inside.1
          omega
      · obtain ⟨z,⟨hz,he⟩,unique⟩ := cover p (by omega) (by omega)
        refine ⟨z,⟨Finset.mem_insert_of_mem hz,he⟩,?_⟩
        rintro u ⟨hu,inside⟩
        rcases Finset.mem_insert.mp hu with rfl|hu
        · exact (lt inside.2).elim
        · exact unique u ⟨hu,inside⟩

end TwoHams
end

/- BlockBoundaries -/
section
namespace TwoHams

structure Tiling (n : ℕ) where
  tiles : Finset Tile
  bounds : ∀ z ∈ tiles, 3 ≤ z.2 ∧ z.1+z.2 ≤ n
  cover : ∀ p < n, ∃! z, z ∈ tiles ∧ z.contains p

namespace Tiling

variable {n : ℕ} [NeZero n] (T : Tiling n)

def cut (p : Fin n) := ∃ z ∈ T.tiles, z.1 = p.val

omit [NeZero n] in
theorem cut_iff {z : Tile} (hz : z ∈ T.tiles) {p : Fin n} (hp : z.contains p.val) :
    T.cut p ↔ z.1 = p.val := by
  refine ⟨?_,fun h => ⟨z,hz,h⟩⟩
  rintro ⟨w,hw,eq⟩
  have wb := T.bounds w hw
  have inside : w.contains p.val := by unfold Tile.contains; omega
  have same := (T.cover _ p.isLt).unique (show w ∈ T.tiles ∧ w.contains p.val from ⟨hw,inside⟩) ⟨hz,hp⟩
  exact same ▸ eq

private theorem next_val (hn : 3 ≤ n) (p : Fin n) :
    (p+1).val = if p.val+1 < n then p.val+1 else 0 := by
  have one : (1 : Fin n).val = 1 := by
    change 1%n = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add_eq_ite,one]
  split_ifs <;> have := p.isLt <;> omega

theorem cut_next (hn : 3 ≤ n) {z : Tile} (hz : z ∈ T.tiles) {p : Fin n}
    (hp : z.contains p.val) : T.cut (p+1) ↔ p.val+1 = z.1+z.2 := by
  have zb := T.bounds z hz
  obtain ⟨l,r⟩ := hp
  by_cases inner : p.val+1 < z.1+z.2
  · have v : (p+1).val = p.val+1 := by rw [next_val hn,if_pos (by omega)]
    rw [T.cut_iff hz (show z.contains (p+1).val from ⟨by omega,by omega⟩),v]
    omega
  · have last : p.val+1 = z.1+z.2 := by omega
    refine iff_of_true ?_ last
    obtain ⟨w,⟨hw,wl,wr⟩,_⟩ := T.cover (p+1).val (p+1).isLt
    refine ⟨w,hw,?_⟩
    rw [next_val hn] at wl wr ⊢
    split_ifs at wl wr ⊢ with h
    · by_contra ne
      have both : w.contains p.val := ⟨by omega,by omega⟩
      have same := (T.cover _ p.isLt).unique (show w ∈ T.tiles ∧ w.contains p.val from ⟨hw,both⟩)
        (show z ∈ T.tiles ∧ z.contains p.val from ⟨hz,l,r⟩)
      subst w
      omega
    · omega

theorem cut_two (hn : 3 ≤ n) {z : Tile} (hz : z ∈ T.tiles) {p : Fin n}
    (hp : z.contains p.val) : T.cut (p+1+1) ↔ p.val+2 = z.1+z.2 := by
  have zb := T.bounds z hz
  have l := hp.1
  have r := hp.2
  by_cases inner : p.val+1 < z.1+z.2
  · have v : (p+1).val = p.val+1 := by rw [next_val hn,if_pos (by omega)]
    rw [T.cut_next hn hz (show z.contains (p+1).val from ⟨by omega,by omega⟩),v]
  · have cut1 := (T.cut_next hn hz hp).mpr (by omega)
    obtain ⟨w,hw,eq⟩ := cut1
    have wb := T.bounds w hw
    have inside : w.contains (p+1).val := ⟨by omega,by omega⟩
    rw [T.cut_next hn hw inside]
    omega

theorem apart (hn : 3 ≤ n) (p : Fin n) (cut : T.cut p) : ¬ T.cut (p+1) ∧ ¬ T.cut (p+1+1) := by
  obtain ⟨z,⟨hz,inside⟩,_⟩ := T.cover p.val p.isLt
  have c := (T.cut_iff hz inside).mp cut
  have b := T.bounds z hz
  rw [T.cut_next hn hz inside,T.cut_two hn hz inside]
  omega

end Tiling
end TwoHams
end

/- Difference -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams

variable {n : ℕ} [NeZero n] {S : Finset ℕ}

def Short (n : ℕ) (S : Finset ℕ) : Prop := ∀ d ∈ S, 0 < d ∧ 2*d < n

def stepEdge (p : Fin n) (d : ℕ) : Sym2 (Fin n) := s(p, p + (d : Fin n))

theorem step_unique {p q : Fin n} {d f : ℕ} (hd : 0 < d ∧ 2*d < n)
    (hf : 0 < f ∧ 2*f < n) (he : stepEdge p d = stepEdge q f) : p = q ∧ d = f := by
  rcases Sym2.eq_iff.mp he with ⟨rfl,h⟩ | ⟨h,h'⟩
  · have hc := congrArg Fin.val (add_left_cancel h)
    simp only [Fin.val_natCast, Nat.mod_eq_of_lt (show d < n by omega),
      Nat.mod_eq_of_lt (show f < n by omega)] at hc
    exact ⟨rfl,hc⟩
  · have hz : ((f+d : ℕ) : Fin n) = 0 := by
      push_cast
      rw [h, add_assoc] at h'
      exact add_left_cancel (h'.trans (add_zero q).symm)
    have hz' := congrArg Fin.val hz
    simp only [Fin.val_natCast, Nat.mod_eq_of_lt (show f+d < n by omega), Fin.val_zero] at hz'
    omega

theorem circulant_edge_iff (short : Short n S) (e : Sym2 (Fin n)) :
    e ∈ (Circulant n S).edgeSet ↔ ∃ d ∈ S, ∃ p : Fin n, e = stepEdge p d := by
  induction e using Sym2.ind with
  | h a b =>
    change (a ≠ b ∧ ((a-b).val ∈ S ∨ (b-a).val ∈ S)) ↔ _
    constructor
    · rintro ⟨_,hab|hba⟩
      · exact ⟨_,hab,b,by simp [stepEdge]⟩
      · exact ⟨_,hba,a,by simp [stepEdge]⟩
    · rintro ⟨d,hd,p,he⟩
      obtain ⟨dp,db⟩ := short d hd
      have val : ((d : Fin n)).val = d := Nat.mod_eq_of_lt (by omega)
      have nz : (d : Fin n) ≠ 0 := by intro hz; rw [hz] at val; simp at val; omega
      rcases Sym2.eq_iff.mp he with ⟨ha,hb⟩|⟨ha,hb⟩ <;> subst a <;> subst b <;> simp_all

def shift (t : Fin n) : Circulant n S →g Circulant n S where
  toFun x := x+t
  map_rel' := (circulantGraph_adj_translate).mpr

def shiftCycle (t : Fin n) (c : Cycle (Circulant n S)) : Cycle (Circulant n S) :=
  ⟨c.base+t, c.walk.map (shift t), c.isCycle.map (add_left_injective t)⟩

@[simp] theorem shift_length (t : Fin n) (c : Cycle (Circulant n S)) :
    (shiftCycle t c).length = c.length := c.walk.length_map _

end TwoHams
end

/- HamiltonSteps -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams

private theorem cycle_graph_ham {n : ℕ} (hn : 3 ≤ n) : Realizes (cycleGraph n) {n} := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3,by omega⟩
  classical
  let c : Cycle (cycleGraph (k+3)) := ⟨_,cycleGraph.cycle k,cycleGraph.isCycle_cycle⟩
  have hc : c.edges.toFinset = (cycleGraph (k+3)).edgeFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      exact mem_edgeFinset.mpr (c.walk.edges_subset_edgeSet (List.mem_toFinset.mp he))
    · have h := (cycleGraph (k+3)).sum_degrees_eq_twice_card_edges
      simp only [cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at h
      change (k+3)*2 = 2*(cycleGraph (k+3)).edgeFinset.card at h
      rw [List.card_toFinset, List.dedup_eq_self.mpr (show c.edges.Nodup from c.isCycle.edges_nodup)]
      change _ ≤ (cycleGraph.cycle k).edges.length
      rw [Walk.length_edges, cycleGraph.length_cycle]
      omega
  refine ⟨{c}, ?_, ?_⟩
  · intro e he
    have he' : e ∈ (cycleGraph (k+3)).edgeFinset := by
      convert he using 0
      congr!
    have hem : e ∈ c.edges := List.mem_toFinset.mp (hc ▸ he')
    rw [Multiset.filter_singleton, if_pos hem, Multiset.card_singleton]
  · simp [lengths,c, SimpleGraph.Cycle.length]

variable {n : ℕ} [NeZero n]

private theorem coprime_injective {d : ℕ} (hn : d.Coprime n) :
    Function.Injective (fun x : Fin n => (d : Fin n)*x) := by
  intro x y h
  have hmod : d*x.val ≡ d*y.val [MOD n] := by
    have h' := congrArg Fin.val h
    simpa [Nat.ModEq, Fin.val_mul] using h'
  exact Fin.ext ((hmod.cancel_left_of_coprime hn.symm).eq_of_lt_of_lt x.isLt y.isLt)

theorem single_ham {d : ℕ} (hs : 0 < d ∧ 2*d < n) (hd : d.Coprime n) :
    Realizes (Circulant n {d}) {n} := by
  let f := fun x : Fin n => (d : Fin n)*x
  have hi : Function.Injective f := coprime_injective hd
  have val : ((d : Fin n)).val = d := Nat.mod_eq_of_lt (by omega)
  have unitVal : (1 : Fin n).val = 1 := by
    change 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  have iffD (x : Fin n) : x.val = d ↔ x = (d : Fin n) := by rw [Fin.ext_iff, val]
  have iffOne (x : Fin n) : x.val = 1 ↔ x = 1 := by rw [Fin.ext_iff, unitVal]
  let iso : cycleGraph n ≃g Circulant n {d} := {
    toEquiv := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
    map_rel_iff' := by
      intro x y
      change (f x ≠ f y ∧ ((f x-f y).val ∈ ({d} : Finset ℕ) ∨ (f y-f x).val ∈ ({d} : Finset ℕ))) ↔ _
      rw [cycleGraph_adj']
      simp only [Finset.mem_singleton, iffD, iffOne]
      have eq1 (x y : Fin n) : f x - f y = (d : Fin n) ↔ x-y = 1 := by
        change (d : Fin n)*x - (d : Fin n)*y = _ ↔ _
        rw [← mul_sub]
        simpa [f] using (show f (x-y) = f 1 ↔ x-y = 1 from hi.eq_iff)
      rw [eq1,eq1,hi.ne_iff]
      constructor
      · exact And.right
      · intro h
        refine ⟨?_,h⟩
        rintro rfl
        have : (0 : Fin n) = 1 := by simpa using h
        have := congrArg Fin.val this
        simp_all }
  exact relabel iso (cycle_graph_ham (by omega))

end TwoHams
end

/- FoldedBlock -/
section
open SimpleGraph

namespace TwoHams

def blockStep (k a b : ℕ) : Prop :=
  a+2 = b ∨ (a+1 = b ∧ (a = 0 ∨ b+1 = k))

def blockGraph (k : ℕ) : SimpleGraph (Fin k) where
  Adj a b := blockStep k a.val b.val ∨ blockStep k b.val a.val
  symm.symm _ _ := Or.symm
  loopless := ⟨fun a h => by simp [blockStep] at h⟩

private def foldIndex {k : ℕ} (i : Fin k) : Fin k :=
  ⟨if 2*i.val < k then 2*i.val else 2*k-1-2*i.val, by
    have := i.isLt
    split <;> omega⟩

private theorem fold_injective {k : ℕ} : Function.Injective (@foldIndex k) := by
  intro i j e
  have h := congrArg Fin.val e
  dsimp only [foldIndex] at h
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  split at h <;> split at h <;> omega

noncomputable def blockIso (k : ℕ) (hk : 3 ≤ k) : cycleGraph k ≃g blockGraph k where
  toEquiv := Equiv.ofBijective foldIndex (Finite.injective_iff_bijective.mp fold_injective)
  map_rel_iff' := by
    let : NeZero k := ⟨by omega⟩
    intro i j
    change (blockStep k (foldIndex i).val (foldIndex j).val ∨
      blockStep k (foldIndex j).val (foldIndex i).val) ↔ _
    rw [cycleGraph_adj']
    have hi := i.isLt
    have hj := j.isLt
    simp only [foldIndex,blockStep]
    rcases lt_trichotomy i j with h | rfl | h
    · rw [Fin.coe_sub_iff_lt.mpr h,Fin.coe_sub_iff_le.mpr h.le]
      have : i.val < j.val := h
      split_ifs <;> omega
    · simp
    · rw [Fin.coe_sub_iff_le.mpr h.le,Fin.coe_sub_iff_lt.mpr h]
      have : j.val < i.val := h
      split_ifs <;> omega

theorem folded_block_cycle (k : ℕ) (hk : 3 ≤ k) : Realizes (blockGraph k) {k} := by
  obtain ⟨a,rfl⟩ : ∃ a, k = a+3 := ⟨k-3,by omega⟩
  let n := a+3
  have sh : 0 < 1 ∧ 2*1 < n := by dsimp [n]; omega
  have one := single_ham sh (Nat.coprime_one_left n)
  have eq : Circulant n {1} = cycleGraph n := by
    ext i j
    change (i ≠ j ∧ ((i-j).val ∈ ({1} : Finset ℕ) ∨ (j-i).val ∈ ({1} : Finset ℕ))) ↔ _
    rw [cycleGraph_adj']
    simp only [Finset.mem_singleton]
    constructor
    · exact And.right
    · intro h
      exact ⟨fun e => by subst j; simp at h,h⟩
  rw [eq] at one
  exact relabel (blockIso n hk) one

end TwoHams
end

/- EmbeddedCycles -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

theorem realizes_map {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (f : V ↪ W) {G : SimpleGraph V} {m : Multiset ℕ} (h : Realizes G m) :
    Realizes (G.map f) m := by
  classical
  let hom := (Embedding.map f G).toHom
  let move (c : Cycle G) : Cycle (G.map f) :=
    ⟨f c.base,c.walk.map hom,c.isCycle.map f.injective⟩
  have edge (c : Cycle G) (e : Sym2 V) :
      f.sym2Map e ∈ (move c).edges ↔ e ∈ c.edges := by
    change _ ∈ (c.walk.map hom).edges ↔ _
    rw [Walk.edges_map,List.mem_map]
    exact ⟨fun ⟨d,hd,eq⟩ => f.sym2Map.injective eq ▸ hd,fun he => ⟨_,he,rfl⟩⟩
  obtain ⟨C,dec,rfl⟩ := h
  refine ⟨C.map move,?_,?_⟩
  · intro e he
    have mem : e ∈ (G.map f).edgeSet := by
      apply mem_edgeFinset.mp
      convert he using 0
      congr!
    rw [edgeSet_map] at mem
    obtain ⟨d,hd,rfl⟩ := mem
    rw [Multiset.filter_map,Multiset.card_map]
    simpa only [Function.comp_def,edge] using dec d (mem_edgeFinset.mpr hd)
  · change Multiset.map _ (Multiset.map move C) = Multiset.map _ C
    rw [Multiset.map_map]
    exact congrArg (fun g => Multiset.map g C) (funext fun c => c.walk.length_map hom)

end TwoHams
end

/- TileCycles -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

variable {n : ℕ} [NeZero n]

private def tileVertex (z : Tile) (i : Fin z.2) : Fin n := ↑(z.1+i.val)

private theorem tile_val {z : Tile} (room : z.1+z.2 ≤ n) (i : Fin z.2) :
    (tileVertex z i : Fin n).val = z.1+i.val :=
  Nat.mod_eq_of_lt (by have := i.isLt; omega)

private def embedding (z : Tile) (room : z.1+z.2 ≤ n) : Fin z.2 ↪ Fin n where
  toFun := tileVertex z
  inj' i j h := by
    have eq := congrArg Fin.val h
    rw [tile_val room,tile_val room] at eq
    exact Fin.ext (Nat.add_left_cancel eq)

private def tileGraph (n : ℕ) [NeZero n] (z : Tile) := (blockGraph z.2).map (tileVertex (n := n) z)

def Tile.uses (z : Tile) (p d : ℕ) : Prop :=
  z.contains p ∧ ((d = 1 ∧ (p = z.1 ∨ p+2 = z.1+z.2)) ∨ (d = 2 ∧ p+2 < z.1+z.2))

private theorem tile_edges {z : Tile} (sz : 3 ≤ z.2) (room : z.1+z.2 ≤ n) (e : Sym2 (Fin n)) :
    e ∈ (tileGraph n z).edgeSet ↔ ∃ p d, e = stepEdge p d ∧ z.uses p.val d := by
  let f := embedding z room
  change e ∈ ((blockGraph z.2).map f).edgeSet ↔ _
  rw [edgeSet_map,Set.mem_image]
  have v (i : Fin z.2) : (f i).val = z.1+i.val := tile_val room i
  have next (i j : Fin z.2) (d : ℕ) (eq : i.val+d = j.val) :
      s(f i,f j) = stepEdge (f i) d := by
    change s(tileVertex z i,tileVertex z j) = s(tileVertex z i,tileVertex z i + (d : Fin n))
    unfold tileVertex
    rw [← eq,← Nat.add_assoc,Nat.cast_add (z.1+i.val) d]
  have forward (i j : Fin z.2) (h : blockStep z.2 i.val j.val) :
      ∃ p d, s(f i,f j) = stepEdge p d ∧ z.uses p.val d := by
    have ii := i.isLt
    have jj := j.isLt
    rcases h with eq|⟨eq,ends⟩
    · refine ⟨f i,2,next i j 2 eq,?_,Or.inr ⟨rfl,?_⟩⟩
      · change z.1 ≤ (f i).val ∧ (f i).val < z.1+z.2
        rw [v]; omega
      · rw [v]; omega
    · refine ⟨f i,1,next i j 1 eq,?_,Or.inl ⟨rfl,?_⟩⟩
      · change z.1 ≤ (f i).val ∧ (f i).val < z.1+z.2
        rw [v]; omega
      · rw [v]; omega
  constructor
  · rintro ⟨u,hu,rfl⟩
    induction u using Sym2.ind with
    | h i j =>
      change blockStep z.2 i.val j.val ∨ blockStep z.2 j.val i.val at hu
      change ∃ p d, s(f i,f j) = stepEdge p d ∧ _
      rcases hu with h|h
      · exact forward i j h
      · rw [Sym2.eq_swap]; exact forward j i h
  · rintro ⟨p,d,rfl,⟨⟨lo,hi⟩,use⟩⟩
    let i : Fin z.2 := ⟨p.val-z.1,by omega⟩
    have bound : i.val+d < z.2 := by dsimp [i]; rcases use with ⟨rfl,h⟩|⟨rfl,h⟩ <;> omega
    let j : Fin z.2 := ⟨i.val+d,bound⟩
    have eq : f i = p := Fin.ext (by rw [v]; dsimp [i]; omega)
    refine ⟨s(i,j),?_,(next i j d rfl).trans (by rw [eq])⟩
    change blockStep z.2 i.val j.val ∨ _
    left
    dsimp [blockStep,j,i]
    rcases use with ⟨rfl,h⟩|⟨rfl,h⟩ <;> omega

theorem tile_cycles (hn : 5 ≤ n) (T : Tiling n) :
    ∃ G : SimpleGraph (Fin n), Realizes G (T.tiles.val.map Prod.snd) ∧
      ∀ e, e ∈ G.edgeSet ↔ ∃ z ∈ T.tiles, ∃ p d, e = stepEdge p d ∧ z.uses p.val d := by
  classical
  have general (B : Finset Tile) (sub : B ⊆ T.tiles) :
      ∃ G : SimpleGraph (Fin n), Realizes G (B.val.map Prod.snd) ∧
        ∀ e, e ∈ G.edgeSet ↔ ∃ z ∈ B, ∃ p d, e = stepEdge p d ∧ z.uses p.val d := by
    induction B using Finset.induction_on with
    | empty =>
      refine ⟨⊥,⟨0,?_,rfl⟩,by simp⟩
      intro e he
      simp at he
    | @insert z B fresh ih =>
      have hz := sub (Finset.mem_insert_self ..)
      obtain ⟨sz,room⟩ := T.bounds z hz
      obtain ⟨G,real,edges⟩ := ih (fun _ h => sub (Finset.mem_insert_of_mem h))
      let H := tileGraph n z
      have hreal : Realizes H {z.2} := realizes_map (embedding z room) (folded_block_cycle z.2 sz)
      have hmem (e) : e ∈ H.edgeSet ↔ _ := tile_edges sz room e
      have separate (e) (he : e ∈ H.edgeSet) (ge : e ∈ G.edgeSet) : False := by
        obtain ⟨p,d,eq,inside,use⟩ := (hmem _).mp he
        obtain ⟨w,hw,q,b,eq',inside',use'⟩ := (edges _).mp ge
        have short (d : ℕ) (h : d = 1 ∨ d = 2) : 0 < d ∧ 2*d < n := by omega
        have pe := (step_unique (short d (by tauto)) (short b (by tauto)) (eq.symm.trans eq')).1
        subst q
        have wz := (T.cover _ p.isLt).unique (show w ∈ T.tiles ∧ w.contains p.val from ⟨sub (Finset.mem_insert_of_mem hw),inside'⟩) ⟨hz,inside⟩
        exact fresh (wz ▸ hw)
      refine ⟨H ⊔ G,?_,?_⟩
      · rw [Finset.insert_val_of_notMem fresh,Multiset.map_cons,← Multiset.singleton_add]
        apply join le_sup_left le_sup_right _ hreal real
        intro e he
        rw [edgeSet_sup] at he
        change e ∈ H.edgeSet ∨ e ∈ G.edgeSet at he
        exact ⟨fun hg hh => separate _ hh hg,he.resolve_left⟩
      · intro e
        rw [edgeSet_sup]
        change (e ∈ H.edgeSet ∨ e ∈ G.edgeSet) ↔ _
        rw [hmem,edges]
        simp only [Finset.mem_insert]
        grind
  exact general _ Finset.Subset.rfl

end TwoHams
end

/- BoundaryHamilton -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

theorem boundary_hamilton {n : ℕ} [NeZero n] (hn : 5 ≤ n) (cut : Fin n → Prop)
    (apart : ∀ p, cut p → ¬ cut (p+1) ∧ ¬ cut (p+1+1)) :
    ∃ G : SimpleGraph (Fin n), Realizes G {n} ∧ ∀ e, e ∈ G.edgeSet ↔
      (∃ p, e = stepEdge p 1 ∧ ¬ cut p ∧ ¬ cut (p+1+1)) ∨
      (∃ p, e = stepEdge p 2 ∧ (cut (p+1) ∨ cut (p+1+1))) := by
  classical
  let f (p : Fin n) := if cut p then p-1 else if cut (p+1) then p+1 else p
  have invol : Function.Involutive f := by
    intro p
    by_cases c : cut p
    · have prev : ¬ cut (p-1) := fun h => (apart _ h).1 (by simpa using c)
      simp [f,c,prev]
    · by_cases s : cut (p+1) <;> simp [f,c,s]
  let F := invol.toPerm f
  let J := Circulant n {1}
  let G := J.map F
  have sh : Short n {1} := by
    intro d hd
    obtain rfl := Finset.mem_singleton.mp hd
    omega
  have edge (p : Fin n) : F.toEmbedding.sym2Map (stepEdge p 1) =
      if cut p then stepEdge (p-1) 2 else if cut (p+1+1) then stepEdge p 2 else stepEdge p 1 := by
    change s(f p,f (p+1)) = _
    have left (p : Fin n) : p-1+2 = p+1 := by rw [← one_add_one_eq_two,← add_assoc,sub_add_cancel]
    have right (p : Fin n) : p+1+1 = p+2 := by rw [add_assoc,one_add_one_eq_two]
    by_cases c : cut p
    · obtain ⟨s,t⟩ := apart _ c
      simp [f,stepEdge,c,s,t,left]
    · by_cases s : cut (p+1)
      · have t := (apart _ s).1
        simp [f,stepEdge,c,s,t]
      · by_cases t : cut (p+1+1)
        · simp [f,stepEdge,c,s,t]
          exact Or.inl (right p)
        · simp [f,stepEdge,c,s,t]
  refine ⟨G,relabel (Iso.map F J) (single_ham (by omega : 0 < 1 ∧ 2*1 < n) (Nat.coprime_one_left n)),?_⟩
  intro e
  change e ∈ (J.map F.toEmbedding).edgeSet ↔ _
  rw [edgeSet_map,Set.mem_image]
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨d,hd,p,rfl⟩ := (circulant_edge_iff sh _).mp hu
    obtain rfl := Finset.mem_singleton.mp hd
    rw [edge]
    split_ifs with c t
    · exact Or.inr ⟨p-1,rfl,Or.inl (by simpa using c)⟩
    · exact Or.inr ⟨p,rfl,Or.inr t⟩
    · exact Or.inl ⟨p,rfl,c,t⟩
  · have source (p : Fin n) : stepEdge p 1 ∈ J.edgeSet :=
      (circulant_edge_iff sh _).mpr ⟨1,by simp,p,rfl⟩
    rintro (⟨p,rfl,c,t⟩ | ⟨p,rfl,s|t⟩)
    · exact ⟨_,source p,by simp [edge,c,t]⟩
    · exact ⟨_,source (p+1),by simp [edge,s]⟩
    · have c : ¬ cut p := fun h => (apart _ h).2 t
      exact ⟨_,source p,by simp [edge,c,t]⟩

end TwoHams
end

/- SizeTwo -/
section
open SimpleGraph

namespace TwoHams

theorem size_two {n : ℕ} [NeZero n] (hn : 5 ≤ n) (m : Multiset ℕ)
    (bounds : ∀ k ∈ m, 3 ≤ k ∧ k ≤ n) (total : m.sum = n) :
    Realizes (Circulant n (jumps 2)) (m+{n}) := by
  classical
  obtain ⟨B,lengths,bb,bc⟩ := lay_blocks m (fun k h => (bounds k h).1) 0
  let T : Tiling n := {
    tiles := B
    bounds z h := by simpa only [Nat.zero_add,total] using (bb z h).2
    cover p hp := bc p (Nat.zero_le _) (by simpa only [Nat.zero_add,total] using hp) }
  obtain ⟨G,gr,ge⟩ := tile_cycles hn T
  obtain ⟨H,hr,he⟩ := boundary_hamilton hn T.cut (T.apart (by omega))
  let F (p : Fin n) (d : ℕ) := (d = 1 ∧ (T.cut p ∨ T.cut (p+1+1))) ∨
    (d = 2 ∧ ¬ T.cut (p+1) ∧ ¬ T.cut (p+1+1))
  have test {z : Tile} (hz : z ∈ T.tiles) (p : Fin n) (hp : z.contains p.val) (d) :
      z.uses p.val d ↔ F p d := by
    dsimp only [F,Tile.uses]
    rw [T.cut_iff hz hp,T.cut_next (by omega) hz hp,T.cut_two (by omega) hz hp]
    have := hp.2
    grind
  have gf (e) : e ∈ G.edgeSet ↔ ∃ p d, e = stepEdge p d ∧ F p d := by
    rw [ge]
    constructor
    · rintro ⟨z,hz,p,d,rfl,h⟩
      exact ⟨p,d,rfl,(test hz p h.1 d).mp h⟩
    · rintro ⟨p,d,rfl,h⟩
      obtain ⟨z,⟨hz,hp⟩,_⟩ := T.cover _ p.isLt
      exact ⟨z,hz,p,d,rfl,(test hz p hp d).mpr h⟩
  let S : Finset ℕ := {1,2}
  have hS : jumps 2 = S := by decide
  rw [hS]
  have short : Short n S := by
    intro d hd
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hd
    omega
  have fd (p d) (h : F p d) : d ∈ S := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton]
    dsimp only [F] at h
    tauto
  have decideH (p : Fin n) (d : ℕ) (hd : d ∈ S) :
      stepEdge p d ∈ H.edgeSet ↔ ¬ F p d := by
    rw [he]
    constructor
    · rintro (⟨q,eq,c,t⟩|⟨q,eq,h⟩)
      · obtain ⟨rfl,rfl⟩ := step_unique (short d hd) (short 1 (by decide)) eq
        simp [F,c,t]
      · obtain ⟨rfl,rfl⟩ := step_unique (short d hd) (short 2 (by decide)) eq
        dsimp only [F]
        tauto
    · intro h
      simp only [S,Finset.mem_insert,Finset.mem_singleton] at hd
      rcases hd with rfl|rfl
      · exact Or.inl ⟨p,rfl,fun c => h (Or.inl ⟨rfl,Or.inl c⟩),fun c => h (Or.inl ⟨rfl,Or.inr c⟩)⟩
      · refine Or.inr ⟨p,rfl,?_⟩
        by_contra! no
        exact h (Or.inr ⟨rfl,no⟩)
  have gl : G ≤ Circulant n S := edgeSet_subset_edgeSet.mp fun e eg => by
    obtain ⟨p,d,rfl,h⟩ := (gf e).mp eg
    exact (circulant_edge_iff short _).mpr ⟨d,fd p d h,p,rfl⟩
  have hl : H ≤ Circulant n S := edgeSet_subset_edgeSet.mp fun e eh => by
    rcases (he e).mp eh with ⟨p,rfl,_⟩|⟨p,rfl,_⟩
    · exact (circulant_edge_iff short _).mpr ⟨1,by decide,p,rfl⟩
    · exact (circulant_edge_iff short _).mpr ⟨2,by decide,p,rfl⟩
  apply join gl hl _ (lengths ▸ gr) hr
  intro e ee
  obtain ⟨d,hd,p,rfl⟩ := (circulant_edge_iff short _).mp ee
  rw [decideH p d hd,gf]
  apply not_congr
  constructor
  · exact fun h => ⟨p,d,rfl,h⟩
  · rintro ⟨q,b,eq,h⟩
    obtain ⟨rfl,rfl⟩ := step_unique (short d hd) (short b (fd q b h)) eq
    exact h

end TwoHams
end

/- EvenPure -/
section
namespace TwoHams

def SmallEven (n : ℕ) [NeZero n] : Prop :=
  ∀ (w x y z l : ℕ) (E : Multiset ℕ), 3 ≤ w ∧ w ≤ 8 → 2*w+1 ≤ n → (w=7 → 20 ≤ n) →
    (l=0 ∨ w=3 ∧ l=1) → E.card ≤ 1 → (∀ k∈E, 6 ≤ k ∧ k<n) →
    (w=5 → E=0 → x%10≠5 ∨ y≠0 ∨ 2≤z) → (smallList n x y z l E).sum=w*n →
    Realizes (Circulant n (jumps w)) (smallList n x y z l E)

theorem triangles_hams_of_even_complements {n : ℕ} [NeZero n] (even : Even n) (hn : 16 ≤ n)
    (sm : SmallEven n)
    (tail : ∀ w h, 2 ≤ w → w ≤ 3 → 1 ≤ h → w+h=n/2-1 → ExtendsCirculant n w (rep h n))
    (comp : ∀ w t h, 4 ≤ w → w ≤ 6 → 2 ≤ h → w+3*t+h=n/2-1 →
      ExtendsCirculant n w (bulk n t 0 0 h))
    (x h : ℕ) (hh : 2 ≤ h) (total : 3*x+h*n=n.choose 2-n/2) :
    MatchedRealizes n (rep x 3+rep h n) := by
  rw [even_edge_budget even] at total
  let s := n/2-1-h
  have upper : h ≤ n/2-1 := by
    by_contra! e
    have := Nat.mul_le_mul_right n (show n/2-1+1 ≤ h by omega)
    nlinarith
  have eq : s+h=n/2-1 := by dsimp [s]; omega
  have weight : 3*x=s*n := by rw [←eq] at total; nlinarith only [total]
  by_cases zero : s=0
  · have xx : x=0 := by rw [zero,Nat.zero_mul] at weight; omega
    simpa [xx,rep,show h=n/2-1 by omega,MatchedRealizes] using all_hamilton_even even (by omega)
  have merge {w l : ℕ} (W : w=2 ∨ w=3)
      (small : Realizes (Circulant n (jumps w)) (rep x 3 + rep l n))
      (sz : w=s+l) (low : l < h) : MatchedRealizes n (rep x 3+rep h n) := by
    have all := (tail w (h-l) (by omega) (by omega) (by omega) (by omega)).join_small small
    simpa only [add_assoc,rep,←Multiset.replicate_add,show l+(h-l)=h by omega] using all
  by_cases one : s=1
  · have small := size_two (n:=n) (by omega) (rep x 3)
      (by intro k hk; obtain ⟨_,rfl⟩ := Multiset.mem_replicate.mp hk; omega)
      (by simp only [rep,Multiset.sum_replicate,smul_eq_mul]; rw [one,Nat.one_mul] at weight; omega)
    apply merge (w:=2) (l:=1) (Or.inl rfl) _ (by omega) (by omega)
    simpa [rep] using small
  by_cases two : s=2
  · have small := sm 3 x 0 0 1 0 (by decide) (by omega) (by omega) (.inr ⟨rfl,rfl⟩) (by simp) (by simp) (by omega) (by simp only [smallList,sum_parts,Multiset.sum_add,Multiset.sum_zero,rep,Multiset.sum_replicate,smul_eq_mul]; rw [two] at weight; omega)
    apply merge (w:=3) (l:=1) (Or.inr rfl) _ (by omega) (by omega)
    simpa [smallList,parts,rep] using small
  by_cases three : s=3
  · have small := sm 3 x 0 0 0 0 (by decide) (by omega) (by omega) (.inl rfl) (by simp) (by simp) (by omega) (by simp [smallList,rep]; rw [three] at weight; omega)
    apply merge (w:=3) (l:=0) (Or.inr rfl) _ (by omega) (by omega)
    simpa [smallList,parts,rep] using small
  let t := (s-4)/3
  let w := s-3*t
  have range : 4 ≤ w ∧ w ≤ 6 ∧ s=w+3*t := by dsimp [w,t]; omega
  have mass : 3*x=w*n+3*(t*n) := by rw [weight,range.2.2,add_mul]; ring
  let y := x-t*n
  have sz : 3*y=w*n := by dsimp [y]; omega
  have small : Realizes (Circulant n (jumps w)) (rep y 3) := by
    obtain ⟨k,hk⟩ := even
    have q := sm w y 0 0 0 0 ⟨by omega,by omega⟩ (by omega) (by omega) (.inl rfl) (by simp) (by simp)
      (by intro hw _; rw [hw] at sz; omega) (by simpa [smallList,rep,Nat.mul_comm] using sz)
    simpa [smallList,parts,rep] using q
  have all := (comp w t h range.1 range.2.1 hh (by omega)).join_small small
  simpa only [bulk,parts,rep,Nat.zero_mul,Multiset.replicate_zero,add_zero,←add_assoc,
    ←Multiset.replicate_add,show y+t*n=x by dsimp [y]; omega] using all

end TwoHams
end

namespace TwoHams
open SimpleGraph AlspachConjecture
variable {V : Type*} {G : SimpleGraph V}
theorem cover_matching {f₁ f₂ : Fintype V} {d₁ d₂ : DecidableEq V}
    {r₁ r₂ : DecidableRel G.Adj} {C : Multiset (Cycle G)}
    (h : @IsCycleDecomposition V f₁ d₁ G r₁ C) : @IsCycleDecomposition V f₂ d₂ G r₂ C := by
  have hf : f₂ = f₁ := Subsingleton.elim _ _
  have hd : d₂ = d₁ := Subsingleton.elim _ _
  have hr : r₂ = r₁ := Subsingleton.elim _ _
  subst f₂ d₂ r₂
  exact h
end TwoHams

open SimpleGraph AlspachConjecture TwoHams
open scoped Classical

theorem stepH2 : OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2]
  intro n ev hn inst sm bulk
  apply triangles_hams_of_even_complements ev hn sm
  · intro w h lo hi hh eq
    obtain ⟨J,hJ,sub,C,cover,size⟩ := bulk w 0 0 0 h ⟨lo,by omega⟩ (by omega)
      (Or.inl ⟨hi,rfl,rfl,rfl,hh⟩) (by omega)
    refine ⟨J,hJ,sub,C,cover_matching cover,?_⟩
    exact size.trans (by simp [rep])
  · intro w t h lo hi hh eq
    exact bulk w t 0 0 h ⟨by omega,by omega⟩ (by omega) (.inr ⟨lo,hh,.inl ⟨rfl,by omega⟩⟩) (by omega)

end Isol2

namespace Isol3








/-! Even-order cycle decompositions. -/

/- Circulant -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

def Circulant (n : ℕ) [NeZero n] (S : Finset ℕ) : SimpleGraph (Fin n) :=
  circulantGraph {d | d.val ∈ S}

open Classical in
def Realizes {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (m : Multiset ℕ) : Prop :=
  ∃ C : Multiset (Cycle G), IsCycleDecomposition G C ∧ lengths C = m

variable {V : Type*} {G H K : SimpleGraph V}

def liftCycle (h : G ≤ K) (c : Cycle G) : Cycle K :=
  ⟨c.base, c.walk.mapLe h, c.isCycle.map (by exact Function.injective_id)⟩

@[simp] theorem lift_edges (h : G ≤ K) (c : Cycle G) :
    (liftCycle h c).edges = c.edges := c.walk.edges_mapLe_eq_edges h

@[simp] theorem lift_length (h : G ≤ K) (c : Cycle G) :
    (liftCycle h c).length = c.length := c.walk.length_mapLe h

open Classical in
private theorem count_lift [DecidableEq V] (h : G ≤ K) (C : Multiset (Cycle G)) (e : Sym2 V) :
    ((C.map (liftCycle h)).filter fun c => e ∈ c.edges).card =
      (C.filter fun c => e ∈ c.edges).card := by
  induction C using Multiset.induction_on with
  | empty => simp
  | cons a s ih => by_cases he : e ∈ a.edges <;> simp [he, ih]

open Classical in
private theorem count_edges [Fintype V] [DecidableEq V] (C : Multiset (Cycle G)) (hc : IsCycleDecomposition G C)
    (e : Sym2 V) : (C.filter fun c => e ∈ c.edges).card = if e ∈ G.edgeSet then 1 else 0 := by
  split_ifs with he
  · exact hc e (mem_edgeFinset.mpr he)
  · suffices C.filter (fun c => e ∈ c.edges) = 0 by simp [this]
    apply Multiset.eq_zero_iff_forall_notMem.mpr
    intro c hc'
    exact he (c.walk.edges_subset_edgeSet (Multiset.mem_filter.mp hc').2)

theorem join [Fintype V] [DecidableEq V] {m r : Multiset ℕ} (hg : G ≤ K) (hh : H ≤ K)
    (partition : ∀ e ∈ K.edgeSet, e ∈ H.edgeSet ↔ e ∉ G.edgeSet)
    (a : Realizes G m) (b : Realizes H r) : Realizes K (m + r) := by
  classical
  obtain ⟨A, hA, rfl⟩ := a
  obtain ⟨B, hB, rfl⟩ := b
  refine ⟨A.map (liftCycle hg) + B.map (liftCycle hh), ?_, ?_⟩
  · intro e he
    rw [Multiset.filter_add, Multiset.card_add, count_lift, count_lift,
      count_edges A hA, count_edges B hB]
    have := partition e (mem_edgeFinset.mp he)
    split_ifs <;> tauto
  · simp [lengths, Multiset.map_map]

end TwoHams
end

/- Ancestor -/
section
namespace TwoHams

abbrev rep (k d : ℕ) := Multiset.replicate k d

def parts (x y z : ℕ) := rep x 3 + rep y 4 + rep z 5

end TwoHams
end

/- SmallSpec -/
section
namespace TwoHams

def jumps (w : ℕ) : Finset ℕ :=
  if w = 5 ∨ w = 6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w

end TwoHams
end

/- EvenComplement -/
section
open SimpleGraph
namespace TwoHams

def MatchedRealizes (n : ℕ) (a : Multiset ℕ) : Prop :=
  ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
    Realizes (completeGraph (Fin n) \ J.spanningCoe) a

def ExtendsCirculant (n : ℕ) [NeZero n] (w : ℕ) (b : Multiset ℕ) : Prop :=
  ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
    Circulant n (jumps w) ≤ completeGraph (Fin n) \ J.spanningCoe ∧
    Realizes ((completeGraph (Fin n) \ J.spanningCoe) \ Circulant n (jumps w)) b

end TwoHams
end

/- BHPSwitch_PolygonSwitch -/
section
namespace OMA.AlspachSwitch

open SimpleGraph Multiset

variable {V : Type*}

def route (a : V) : List V → V → Multiset (Sym2 V)
  | [], b => {s(a,b)}
  | x :: xs, b => s(a,x) ::ₘ route x xs b

theorem route_split (a b c : V) (xs ys : List V) :
    route a (xs ++ b :: ys) c = route a xs b + route b ys c := by
  induction xs generalizing a with
  | nil => simp [route]
  | cons x xs ih => simp [route, ih]

theorem route_reverse (a b : V) (xs : List V) :
    route a xs.reverse b = route b xs a := by
  induction xs generalizing a b with
  | nil => simp [route, Sym2.eq_swap]
  | cons x xs ih =>
    rw [List.reverse_cons, route_split, ih, route, route, add_comm, singleton_add]
    congr 1
    exact Sym2.eq_swap

private theorem zip_route (a b : V) (xs : List V) :
    (List.zipWith (s(·,·)) (a :: (xs ++ [b])) (xs ++ [b]) : List (Sym2 V)) =
      (match xs with
        | [] => [s(a,b)]
        | x :: ys => s(a,x) :: List.zipWith (s(·,·)) (x :: (ys ++ [b])) (ys ++ [b])) := by
  cases xs <;> rfl

private theorem coe_zip_route (a b : V) (xs : List V) :
    (↑(List.zipWith (s(·,·)) (a :: (xs ++ [b])) (xs ++ [b])) : Multiset (Sym2 V)) =
      route a xs b := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => rw [zip_route]; exact congrArg (s(a,x) ::ₘ ·) (ih x)

theorem realize_polygon (u : V) (xs : List V) (hs : (u :: xs).Nodup) (hl : 2 ≤ xs.length) :
    ∃ C : Cycle (completeGraph V), C.length = xs.length + 1 ∧
      (C.edges : Multiset (Sym2 V)) = route u xs u := by
  have ht : (xs ++ [u]).Nodup := by
    simp [List.nodup_append]
    exact ⟨(List.nodup_cons.mp hs).2, fun _ h e => (List.nodup_cons.mp hs).1 (e ▸ h)⟩
  have chain : (u :: (xs ++ [u])).IsChain (completeGraph V).Adj := by
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      apply List.isChain_cons_cons.mpr
      exact ⟨fun e => (List.nodup_cons.mp hs).1 (List.mem_cons.mpr (Or.inl e)), ht.isChain⟩
  let p := Walk.ofSupport (u :: (xs ++ [u])) (by simp) chain
  let q : (completeGraph V).Walk u u := p.copy rfl (by simp)
  have hsup : q.support = u :: (xs ++ [u]) := by rw [show q.support = p.support from Walk.support_copy .., Walk.support_ofSupport]
  have hlen : q.length = xs.length + 1 := by
    have h := q.length_support
    rw [hsup] at h
    simp at h
    omega
  have cyc : q.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨?_, by omega⟩
    rw [Walk.isPath_def, q.support_tail_of_not_nil (Walk.not_nil_iff_lt_length.mpr (by omega)),
      hsup, List.tail_cons]
    exact ht
  refine ⟨⟨u, q, cyc⟩, hlen, ?_⟩
  change (q.edges : Multiset (Sym2 V)) = _
  rw [Walk.edges_eq_zipWith_support, hsup, List.tail_cons, coe_zip_route]

theorem read_polygon [DecidableEq V] (C : Cycle (completeGraph V)) (u : V)
    (hu : u ∈ C.walk.support) :
    ∃ xs : List V, (u :: xs).Nodup ∧ 2 ≤ xs.length ∧
      C.length = xs.length + 1 ∧ (C.edges : Multiset (Sym2 V)) = route u xs u ∧
      ∀ x, x ∈ u :: xs ↔ x ∈ C.walk.support := by
  let p := C.walk.rotate u hu
  have h := C.isCycle.rotate hu
  change p.IsCycle at h
  let xs := p.tail.support.dropLast
  have eqs : p.support = u :: (xs ++ [u]) := by
    rw [← p.cons_tail_support, ← p.support_tail_of_not_nil h.not_nil, ← p.tail.dropLast_support_concat]
  have hn := h.nodup_dropLast_support
  rw [eqs, ← List.cons_append, List.dropLast_concat] at hn
  have hl : C.length = xs.length + 1 := by
    have e := p.length_support
    rw [eqs] at e
    change C.walk.length = _
    simpa [p, Nat.add_assoc] using e.symm
  have h3 := C.isCycle.three_le_length
  change 3 ≤ C.length at h3
  refine ⟨xs, hn, by omega, hl, ?_, ?_⟩
  · change (C.walk.edges : Multiset (Sym2 V)) = _
    rw [← Multiset.coe_eq_coe.mpr (C.walk.rotate_edges u hu).perm]
    change (p.edges : Multiset (Sym2 V)) = _
    rw [Walk.edges_eq_zipWith_support, eqs, List.tail_cons, coe_zip_route]
  · intro x
    rw [← C.walk.mem_support_rotate_iff u hu]
    change _ ↔ x ∈ p.support
    simp [eqs, or_comm]

theorem switch_two_arcs (u v : V) (A B : List V) (h : (u :: (A ++ v :: B)).Nodup)
    (hl : 2 ≤ (A ++ v :: B).length) (i j : Bool) :
    ∃ C : Cycle (completeGraph V), C.length = (A ++ v :: B).length + 1 ∧
      (C.edges : Multiset (Sym2 V)) =
        (if i then route v A u else route u A v) +
        (if j then route u B v else route v B u) := by
  let orient (flag : Bool) (xs : List V) := if flag then xs.reverse else xs
  have perm (flag : Bool) (xs : List V) : (orient flag xs).Perm xs := by
    cases flag <;> simp [orient]
  have hp := (perm i A).append ((perm j B).cons v)
  obtain ⟨C, hlen, he⟩ := realize_polygon u _ (((hp.cons u).nodup_iff).mpr h)
    (hp.length_eq.symm ▸ hl)
  refine ⟨C, hlen.trans (congrArg (· + 1) hp.length_eq), ?_⟩
  rw [he, route_split]
  cases i <;> cases j <;> simp [orient, route_reverse]

end OMA.AlspachSwitch
end

/- BHPSwitch_PinList -/
section
namespace OMA.AlspachSwitch

def pins {V : Type*} (pairs : List (V × V)) : List V :=
  pairs.flatMap fun p => [p.1, p.2]

end OMA.AlspachSwitch
end

/- BHPSwitch_SwitchArcs -/
section
namespace OMA.AlspachSwitch

open Multiset SimpleGraph

variable {V : Type*} [DecidableEq V]

def Outside (u v x : V) : Prop := x ≠ u ∧ x ≠ v

instance (u v x : V) : Decidable (Outside u v x) := inferInstanceAs (Decidable (_ ∧ _))

def incidence (u v x : V) (E : Multiset (Sym2 V)) : ℕ :=
  if Outside u v x then E.count s(u,x) + E.count s(v,x) else 0

theorem incidence_add (u v x : V) (E F : Multiset (Sym2 V)) :
    incidence u v x (E + F) = incidence u v x E + incidence u v x F := by
  by_cases h : Outside u v x <;> simp [incidence, h]
  omega

private theorem incidence_cross {u v a x : V} (hne : u ≠ v)
    (ha : a = u ∨ a = v) (hx : Outside u v x) (t : V) :
    incidence u v t {s(a,x)} = if x = t then 1 else 0 := by
  rcases ha with rfl | rfl <;> unfold Outside at hx <;>
    simp [incidence, Outside, count_singleton, hne, Ne.symm hne] <;> grind

private theorem incidence_same {u v a b : V}
    (h : (Outside u v a ∧ Outside u v b) ∨
      ((a = u ∨ a = v) ∧ (b = u ∨ b = v))) (t : V) :
    incidence u v t {s(a,b)} = 0 := by
  simp [incidence, Outside, count_singleton]
  unfold Outside at h
  grind

private def inner (x : V) : List V → Multiset (Sym2 V)
  | [] => 0
  | y :: ys => s(x,y) ::ₘ inner y ys

omit [DecidableEq V] in
private theorem ends_inner (a b x : V) (ys : List V) :
    route a (x :: ys) b =
      {s(a,x)} + {s(b,(x :: ys).getLast (by simp))} + inner x ys := by
  induction ys generalizing a x with
  | nil => simp [route, inner, Sym2.eq_swap]
  | cons y ys ih =>
    rw [route, ih x y]
    simp [inner, add_comm]

structure EdgeRule (u v : V) (S : Set V) (f : Sym2 V → Sym2 V) : Prop where
  fixed (a b : V) : ((Outside u v a ∧ Outside u v b) ∨
    ((a = u ∨ a = v) ∧ (b = u ∨ b = v))) → f s(a,b) = s(a,b)
  flip (a x : V) : (a = u ∨ a = v) → Outside u v x →
    x ∈ S → f s(a,x) = s(Equiv.swap u v a,x)
  keep (a x : V) : (a = u ∨ a = v) → Outside u v x →
    x ∉ S → f s(a,x) = s(a,x)

private theorem inner_fixed {u v x : V} {S : Set V} {f : Sym2 V → Sym2 V}
    (rule : EdgeRule u v S f) (ys : List V) (h : ∀ t ∈ x :: ys, Outside u v t) :
    (inner x ys).map f = inner x ys := by
  induction ys generalizing x with
  | nil => simp [inner]
  | cons y ys ih =>
    simp only [inner, map_cons]
    rw [rule.fixed x y (Or.inl ⟨h _ (by simp), h _ (by simp)⟩),
      ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]

private theorem inner_incidence {u v x : V} (t : V) (ys : List V)
    (h : ∀ k ∈ x :: ys, Outside u v k) : incidence u v t (inner x ys) = 0 := by
  induction ys generalizing x with
  | nil => simp [inner, incidence]
  | cons y ys ih =>
    rw [inner, ← singleton_add, incidence_add,
      incidence_same (Or.inl ⟨h _ (by simp), h _ (by simp)⟩),
      ih (fun k hk => h k (List.mem_cons_of_mem _ hk)), zero_add]

def compatible (S : Set V) (ps : List (V × V)) : Prop :=
  ∀ p ∈ ps, p.1 ∈ S ↔ p.2 ∈ S

theorem arc_pairs {u v : V} (hne : u ≠ v) (a b : V) (ha : a = u ∨ a = v)
    (hb : b = u ∨ b = v) (xs : List V) (outside : ∀ t ∈ xs, Outside u v t) :
    ∃ ps : List (V × V),
      (∀ t, (pins ps).count t = incidence u v t (route a xs b)) ∧
      ∀ (S : Set V) (f : Sym2 V → Sym2 V), EdgeRule u v S f → compatible S ps →
        ∃ i : Bool, (route a xs b).map f =
          if i then route (Equiv.swap u v a) xs (Equiv.swap u v b) else route a xs b := by
  cases xs with
  | nil =>
    refine ⟨[], fun t => ?_, fun S f rule _ => ⟨false, ?_⟩⟩
    · simp [route, pins, incidence_same (Or.inr ⟨ha, hb⟩)]
    · simp [route, rule.fixed a b (Or.inr ⟨ha, hb⟩)]
  | cons x ys =>
    let y := (x :: ys).getLast (by simp)
    have hx := outside x (by simp)
    have hy := outside y (List.getLast_mem _)
    refine ⟨[(x,y)], ?_, ?_⟩
    · intro t
      rw [ends_inner, incidence_add, incidence_add, incidence_cross hne ha hx,
        incidence_cross hne hb hy, inner_incidence t ys outside]
      by_cases e : x = t <;> by_cases e' : y = t <;> simp_all [pins, y]
    · intro S f rule hp
      have hxy : x ∈ S ↔ y ∈ S := hp (x,y) (by simp)
      by_cases sel : x ∈ S
      · refine ⟨true, ?_⟩
        simp only [if_true, ends_inner, Multiset.map_add, map_singleton]
        rw [rule.flip a x ha hx sel, rule.flip b y hb hy (hxy.mp sel),
          inner_fixed rule ys outside]
      · refine ⟨false, ?_⟩
        simp only [Bool.false_eq_true, if_false, ends_inner, Multiset.map_add, map_singleton]
        rw [rule.keep a x ha hx sel, rule.keep b y hb hy (fun h => sel (hxy.mpr h)),
          inner_fixed rule ys outside]

def CyclePairs (u v : V) (C : Cycle (completeGraph V)) (ps : List (V × V)) : Prop :=
  (∀ t, (pins ps).count t = incidence u v t (C.edges : Multiset (Sym2 V))) ∧
  ∀ (S : Set V) (f : Sym2 V → Sym2 V), EdgeRule u v S f → compatible S ps →
    ∃ C' : Cycle (completeGraph V), C'.length = C.length ∧
      (C'.edges : Multiset (Sym2 V)) = (C.edges : Multiset (Sym2 V)).map f

private theorem cycle_pairs_rooted {u v a b : V} (hne : u ≠ v)
    (order : (a = u ∧ b = v) ∨ (a = v ∧ b = u)) (C : Cycle (completeGraph V))
    (ha : a ∈ C.walk.support) : ∃ ps, CyclePairs u v C ps := by
  have pa : a = u ∨ a = v := by tauto
  have pb : b = u ∨ b = v := by tauto
  have swapA : Equiv.swap u v a = b := by rcases order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  have swapB : Equiv.swap u v b = a := by rcases order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  obtain ⟨xs, nd, sz, len, ed, _⟩ := read_polygon C a ha
  by_cases present : b ∈ xs
  · obtain ⟨A, B, rfl⟩ := List.mem_iff_append.mp present
    have extA : ∀ t ∈ A, Outside u v t := by
      simp [List.nodup_append] at nd
      unfold Outside
      grind
    have extB : ∀ t ∈ B, Outside u v t := by
      simp [List.nodup_append] at nd
      unfold Outside
      grind
    obtain ⟨ps, hp, sp⟩ := arc_pairs hne a b pa pb A extA
    obtain ⟨qs, hq, sq⟩ := arc_pairs hne b a pb pa B extB
    rw [route_split] at ed
    refine ⟨ps ++ qs, ?_, ?_⟩
    · intro t
      rw [ed, incidence_add, ← hp, ← hq]
      simp [pins]
    · intro S f rule comp
      obtain ⟨i, hi⟩ := sp S f rule (fun p h => comp p (List.mem_append_left _ h))
      obtain ⟨j, hj⟩ := sq S f rule (fun p h => comp p (List.mem_append_right _ h))
      obtain ⟨C', hl, he⟩ := switch_two_arcs a b A B nd sz i j
      refine ⟨C', hl.trans len.symm, ?_⟩
      rw [ed, Multiset.map_add, hi, hj, swapA, swapB, he]
  · have ext : ∀ t ∈ xs, Outside u v t := by
      have := (List.nodup_cons.mp nd).1
      unfold Outside
      grind
    obtain ⟨ps, hp, sp⟩ := arc_pairs hne a a pa pa xs ext
    refine ⟨ps, fun t => ed ▸ hp t, ?_⟩
    intro S f rule comp
    obtain ⟨i, hi⟩ := sp S f rule comp
    rw [ed, hi, swapA]
    cases i with
    | false => exact ⟨C, rfl, ed⟩
    | true =>
      obtain ⟨C', hl, he⟩ := realize_polygon b xs
        (List.nodup_cons.mpr ⟨present, (List.nodup_cons.mp nd).2⟩) sz
      exact ⟨C', hl.trans len.symm, he⟩

theorem cycle_pairs {u v : V} (hne : u ≠ v) (C : Cycle (completeGraph V)) :
    ∃ ps, CyclePairs u v C ps := by
  by_cases hu : u ∈ C.walk.support
  · exact cycle_pairs_rooted hne (Or.inl ⟨rfl,rfl⟩) C hu
  by_cases hv : v ∈ C.walk.support
  · exact cycle_pairs_rooted hne (Or.inr ⟨rfl,rfl⟩) C hv
  have outside (a b : V) (h : s(a,b) ∈ C.edges) : Outside u v a ∧ Outside u v b := by
    have := C.walk.fst_mem_support_of_mem_edges h
    have := C.walk.snd_mem_support_of_mem_edges h
    unfold Outside
    grind
  refine ⟨[], ?_, ?_⟩
  · intro t
    have h₁ : s(u,t) ∉ C.edges := fun h => (outside _ _ h).1.1 rfl
    have h₂ : s(v,t) ∉ C.edges := fun h => (outside _ _ h).1.2 rfl
    simp [pins, incidence, h₁, h₂]
  · intro S f rule _
    refine ⟨C, rfl, ?_⟩
    conv_lhs => rw [← Multiset.map_id (C.edges : Multiset (Sym2 V))]
    apply Multiset.map_congr rfl
    intro e he
    induction e using Sym2.ind with
    | h a b => exact (rule.fixed _ _ (Or.inl (outside _ _ he))).symm

end OMA.AlspachSwitch
end

/- BHPSwitch_SwitchEndpoints -/
section
namespace OMA.AlspachSwitch

open SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem connected_other_end (con : G.Connected) (bound : ∀ v, G.degree v ≤ 2)
    (x : V) (hx : G.degree x = 1) : ∃! y, y ≠ x ∧ G.degree y = 1 := by
  classical
  let ends := Finset.univ.filter (fun v => G.degree v = 1)
  have hL := con.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← G.edgeFinset_card] at hL
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun v _ =>
    show G.degree v + (if G.degree v = 1 then 1 else 0) ≤ 2 by
      split_ifs with h <;> have := bound v <;> omega)
  rw [Finset.sum_add_distrib, G.sum_degrees_eq_twice_card_edges] at hsum
  have hend : ends.card ≤ 2 := by
    simp [ends] at hsum ⊢
    omega
  obtain ⟨y, hy, k, hodd⟩ := G.exists_ne_odd_degree_of_exists_odd_degree x (by simp [hx])
  have hy1 : G.degree y = 1 := by have := bound y; omega
  have hxmem : x ∈ ends := by simp [ends, hx]
  have he := Finset.card_erase_of_mem hxmem
  have small := Finset.card_le_one.mp (by omega : (ends.erase x).card ≤ 1)
  refine ⟨y, ⟨hy, hy1⟩, ?_⟩
  rintro z ⟨hz, hz1⟩
  exact small z (by simp [ends, hz, hz1]) y (by simp [ends, hy, hy1])

theorem unique_other_end (bound : ∀ v, G.degree v ≤ 2) (x : V) (hx : G.degree x = 1) :
    ∃! y, y ≠ x ∧ G.Reachable x y ∧ G.degree y = 1 := by
  classical
  let C := G.connectedComponentMk x
  let : Fintype C := Subtype.fintype _
  have deg (v : C) : C.toSimpleGraph.degree v = G.degree v.val := by
    have hs : G.neighborSet v.val ⊆ C.supp := by
      intro w hw
      exact (ConnectedComponent.sound (show G.Adj v.val w from hw).reachable.symm).trans v.property
    convert! degree_induce_of_neighborSet_subset (v := v) hs using 1
    unfold SimpleGraph.degree
    congr 1
    ext w
    simp only [mem_neighborFinset]
    rfl
  let start : C := ⟨x, rfl⟩
  obtain ⟨y, ⟨hne, hy⟩, unique⟩ := connected_other_end C.toSimpleGraph C.connected_toSimpleGraph
    (fun v => (deg v).trans_le (bound _)) start ((deg start).trans hx)
  refine ⟨y.val, ⟨fun e => hne (Subtype.ext e), C.reachable_of_mem_supp start.property y.property,
    (deg y).symm.trans hy⟩, ?_⟩
  rintro z ⟨hz, hr, hz1⟩
  let z' : C := ⟨z, ConnectedComponent.sound hr.symm⟩
  exact congrArg Subtype.val (unique z' ⟨fun e => hz (congrArg Subtype.val e), (deg z').trans hz1⟩)

end OMA.AlspachSwitch
end

/- BHPSwitch_PackingSwitch -/
section
namespace OMA.AlspachSwitch

open SimpleGraph

private def incidenceGraph {V D : Type*} (label : D → V) (mate : D → D)
    (inv : Function.Involutive mate) (free : ∀ d, mate d ≠ d) : SimpleGraph (V ⊕ D) where
  Adj a b := match a, b with
    | .inl _, .inl _ => False
    | .inl x, .inr d | .inr d, .inl x => label d = x
    | .inr c, .inr d => mate c = d
  symm := by
    constructor
    rintro (_ | a) (_ | b) h <;> try exact h
    change mate a = b at h
    subst b
    exact inv a
  loopless := by
    constructor
    rintro (_ | d)
    · exact id
    · exact free d

theorem select_pairs {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
    (label : D → V) (mate : D → D) (inv : Function.Involutive mate)
    (free : ∀ d, mate d ≠ d)
    (count : V → ℕ) (hc : ∀ v, count v = (Finset.univ.filter (label · = v)).card)
    (bound : ∀ v, count v ≤ 2) (w : V) (hw : count w = 1) :
    ∃ z : V, z ≠ w ∧ count z = 1 ∧ ∃ S : Set V,
      (∀ d, label d ∈ S ↔ label (mate d) ∈ S) ∧
      ∀ x, count x = 1 → (x ∈ S ↔ x = w ∨ x = z) := by
  classical
  let G := incidenceGraph label mate inv free
  have left (v : V) : G.degree (.inl v) = count v := by
    have h : G.neighborFinset (.inl v) =
        (Finset.univ.filter (label · = v)).map (Function.Embedding.inr) := by
      ext x
      cases x <;> rw [SimpleGraph.mem_neighborFinset] <;> simp [G, incidenceGraph]
    rw [← G.card_neighborFinset_eq_degree, h, Finset.card_map, ← hc]
  have right (d : D) : G.degree (.inr d) = 2 := by
    have h : G.neighborFinset (.inr d) = {Sum.inl (label d), Sum.inr (mate d)} := by
      ext x
      cases x <;> rw [SimpleGraph.mem_neighborFinset] <;> simp [G, incidenceGraph, eq_comm]
    rw [← G.card_neighborFinset_eq_degree, h]
    simp
  have hb : ∀ v, G.degree v ≤ 2 := by
    rintro (x | d)
    · exact (left x).trans_le (bound x)
    · exact (right d).le
  obtain ⟨y, ⟨hne, hr, hy⟩, unique⟩ := unique_other_end G hb (.inl w) ((left w).trans hw)
  cases y with
  | inr d => simp [right] at hy
  | inl z =>
    refine ⟨z, fun h => hne (congrArg Sum.inl h), (left z).symm.trans hy,
      {x | G.Reachable (.inl w) (.inl x)}, ?_, ?_⟩
    · intro d
      have h₁ : G.Adj (.inl (label d)) (.inr d) := rfl
      have h₂ : G.Adj (.inr d) (.inr (mate d)) := rfl
      have h₃ : G.Adj (.inr (mate d)) (.inl (label (mate d))) := rfl
      have h := (h₁.reachable.trans h₂.reachable).trans h₃.reachable
      exact ⟨(·.trans h), (·.trans h.symm)⟩
    · intro x hx
      constructor
      · intro h
        by_cases e : x = w
        · exact Or.inl e
        · exact Or.inr (Sum.inl.inj (unique (.inl x) ⟨fun q => e (Sum.inl.inj q), h,
              (left x).trans hx⟩))
      · rintro (rfl | rfl)
        · exact Reachable.rfl
        · exact hr

private def pinAt {V : Type*} (pairs : List (V × V)) (d : Fin pairs.length × Bool) : V :=
  if d.2 then pairs[d.1].1 else pairs[d.1].2

private theorem pin_fiber {V : Type*} [DecidableEq V] (pairs : List (V × V)) (v : V) :
    (Finset.univ.filter (fun d => pinAt pairs d = v)).card = (pins pairs).count v := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  induction pairs with
  | nil => simp [pins]
  | cons p ps ih =>
    erw [Fin.sum_univ_succ (n := ps.length) (fun x => ∑ y : Bool, if pinAt (p :: ps) (x, y) = v then 1 else 0)]
    simp only [pinAt, Fin.getElem_fin, List.getElem_cons_succ, Fin.val_succ,
      Fin.val_zero, List.getElem_cons_zero] at ih ⊢
    rw [ih]
    by_cases h₁ : p.1 = v <;> by_cases h₂ : p.2 = v <;>
      simp [pins, h₁, h₂] <;> omega

theorem select_from_list {V : Type*} [Fintype V] [DecidableEq V] (pairs : List (V × V))
    (bound : ∀ x, (pins pairs).count x ≤ 2) (w : V) (hw : (pins pairs).count w = 1) :
    ∃ z, z ≠ w ∧ (pins pairs).count z = 1 ∧ ∃ S : Set V,
      (∀ p ∈ pairs, p.1 ∈ S ↔ p.2 ∈ S) ∧
      ∀ x, (pins pairs).count x = 1 → (x ∈ S ↔ x = w ∨ x = z) := by
  let mate (d : Fin pairs.length × Bool) := (d.1, !d.2)
  obtain ⟨z, hne, hz, S, hp, hs⟩ := select_pairs (pinAt pairs) mate
    (by rintro ⟨i,b⟩; cases b <;> rfl)
    (by rintro ⟨i,b⟩; cases b <;> simp [mate]) _ (fun x => (pin_fiber pairs x).symm)
    bound w hw
  refine ⟨z, hne, hz, S, ?_, hs⟩
  intro p h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  exact hp (⟨i, hi⟩, true)

open Multiset

variable {V : Type*} [DecidableEq V]

abbrev Family (V : Type*) := Multiset (Cycle (completeGraph V))

def covered (P : Family V) : Multiset (Sym2 V) :=
  P.bind fun C => (C.edges : Multiset (Sym2 V))

theorem family_pairs {u v : V} (hne : u ≠ v) (P : Family V) :
    ∃ ps : List (V × V), (∀ x, (pins ps).count x = incidence u v x (covered P)) ∧
      ∀ (S : Set V) (f : Sym2 V → Sym2 V), EdgeRule u v S f → compatible S ps →
        ∃ P' : Family V, P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
          covered P' = (covered P).map f ∧
          P.Rel (fun C D => D.length = C.length ∧
            (D.edges : Multiset (Sym2 V)) = (C.edges : Multiset (Sym2 V)).map f) P' := by
  induction P using Multiset.induction_on with
  | empty => exact ⟨[], by simp [pins, incidence, covered], fun _ _ _ _ => ⟨0, by simp, by simp [covered], .zero⟩⟩
  | cons C P ih =>
    obtain ⟨ps, hc, sc⟩ := cycle_pairs hne C
    obtain ⟨qs, hp, sp⟩ := ih
    refine ⟨ps ++ qs, ?_, ?_⟩
    · intro x
      simp only [covered, cons_bind, incidence_add, ← hc, show incidence u v x
        (P.bind fun c => (c.edges : Multiset (Sym2 V))) = (pins qs).count x from (hp x).symm]
      simp [pins]
    · intro S f rule comp
      obtain ⟨C', hC', eC'⟩ := sc S f rule (fun p h => comp p (List.mem_append_left _ h))
      obtain ⟨P', hP', eP', related⟩ := sp S f rule (fun p h => comp p (List.mem_append_right _ h))
      exact ⟨C' ::ₘ P', by simp [hC', hP'], by
        simp only [covered, cons_bind, Multiset.map_add] at *
        rw [eC', eP'], .cons ⟨hC',eC'⟩ related⟩

noncomputable def edgeSwap (u v : V) (S : Set V) (e : Sym2 V) : Sym2 V := by
  classical
  exact if ∃ x ∈ e, Outside u v x ∧ x ∈ S then e.map (Equiv.swap u v) else e

theorem edgeSwap_rule (u v : V) (S : Set V) : EdgeRule u v S (edgeSwap u v S) := by
  classical
  constructor
  · intro a b h
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simp [edgeSwap, Equiv.swap_apply_of_ne_of_ne ha.1 ha.2, Equiv.swap_apply_of_ne_of_ne hb.1 hb.2]
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [edgeSwap, Outside]
  · intro a x ha hx hs
    rw [edgeSwap, if_pos ⟨x, Sym2.mem_mk_right .., hx, hs⟩, Sym2.map_mk,
      Equiv.swap_apply_of_ne_of_ne hx.1 hx.2]
  · intro a x ha hx hs
    rw [edgeSwap, if_neg]
    rintro ⟨t, ht, ht', st⟩
    rcases Sym2.mem_iff.mp ht with rfl | rfl
    · rcases ha with rfl | rfl <;> simp [Outside] at ht'
    · exact hs st

theorem edgeSwap_involutive (u v : V) (S : Set V) :
    Function.Involutive (edgeSwap u v S) := by
  classical
  let g := Equiv.swap u v
  have outside (x : V) : Outside u v (g x) ↔ Outside u v x := by
    by_cases e : x = u
    · simp [g, e, Outside]
    by_cases e' : x = v
    · simp [g, e', Outside]
    simp [g, Equiv.swap_apply_of_ne_of_ne e e']
  intro e
  let sel (e : Sym2 V) := ∃ x ∈ e, Outside u v x ∧ x ∈ S
  have he : sel (e.map g) ↔ sel e := by
    constructor
    · rintro ⟨x, hx, ho, hs⟩
      obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.mp hx
      have h := (outside y).mp ho
      exact ⟨y, hy, h, by simpa [g, Equiv.swap_apply_of_ne_of_ne h.1 h.2] using hs⟩
    · rintro ⟨x, hx, ho, hs⟩
      exact ⟨x, Sym2.mem_map.mpr ⟨x, hx, Equiv.swap_apply_of_ne_of_ne ho.1 ho.2⟩, ho, hs⟩
  by_cases h : sel e
  · have step : edgeSwap u v S e = e.map g := if_pos h
    rw [step, edgeSwap, if_pos (he.mpr h)]
    induction e using Sym2.ind with
    | h a b => simp [g]
  · have step : edgeSwap u v S e = e := if_neg h
    rw [step, step]

theorem switch_count {u v : V} (S : Set V) (E : Multiset (Sym2 V)) (e : Sym2 V) :
    (E.map (edgeSwap u v S)).count e = E.count (edgeSwap u v S e) := by
  let f := edgeSwap u v S
  have inv := edgeSwap_involutive u v S
  exact (congrArg (fun k => (E.map f).count k) (inv e)).symm.trans
    (count_map_eq_count' f E inv.injective (f e))

theorem equal_swap_image {u v : V} (E : Multiset (Sym2 V)) (hE : E.Nodup)
    (S T : Set V) (same : ∀ x, incidence u v x E = 1 → (x ∈ S ↔ x ∈ T)) :
    E.map (edgeSwap u v S) = E.map (edgeSwap u v T) := by
  classical
  let rS := edgeSwap_rule u v S
  let rT := edgeSwap_rule u v T
  have cross (a x : V) (ha : a = u ∨ a = v) (hx : Outside u v x) :
      E.count (edgeSwap u v S s(a,x)) = E.count (edgeSwap u v T s(a,x)) := by
    by_cases e : incidence u v x E = 1
    · by_cases h : x ∈ S
      · rw [rS.flip _ _ ha hx h, rT.flip _ _ ha hx ((same x e).mp h)]
      · rw [rS.keep _ _ ha hx h, rT.keep _ _ ha hx (fun h' => h ((same x e).mpr h'))]
    · have h₁ := nodup_iff_count_le_one.mp hE s(u,x)
      have h₂ := nodup_iff_count_le_one.mp hE s(v,x)
      simp [incidence, hx] at e
      have eq : E.count s(u,x) = E.count s(v,x) := by omega
      by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;>
        simp only [rS.flip _ _ ha hx, rT.flip _ _ ha hx, rS.keep _ _ ha hx,
          rT.keep _ _ ha hx, hs, ht, not_false_eq_true] <;>
        rcases ha with rfl | rfl <;> simp_all
  ext e
  rw [switch_count, switch_count]
  induction e using Sym2.ind with
  | h a b =>
    by_cases ha : Outside u v a <;> by_cases hb : Outside u v b
    · rw [rS.fixed _ _ (Or.inl ⟨ha,hb⟩), rT.fixed _ _ (Or.inl ⟨ha,hb⟩)]
    · rw [Sym2.eq_swap (a := a)]
      exact cross b a (by unfold Outside at hb; tauto) ha
    · exact cross a b (by unfold Outside at ha; tauto) hb
    · have both : (a = u ∨ a = v) ∧ (b = u ∨ b = v) := by unfold Outside at *; tauto
      rw [rS.fixed _ _ (Or.inr both), rT.fixed _ _ (Or.inr both)]

theorem packing_switch_tracked [Fintype V] {u v : V} (hne : u ≠ v) (P : Family V)
    (pack : (covered P).Nodup) (w : V) (hw : incidence u v w (covered P) = 1) :
    ∃ z, z ≠ w ∧ incidence u v z (covered P) = 1 ∧
      ∃ P' : Family V, (covered P').Nodup ∧ P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
        covered P' = (covered P).map (edgeSwap u v {w,z}) ∧
        ∃ S : Set V, P.Rel (fun C D => D.length = C.length ∧
          (D.edges : Multiset (Sym2 V)) = (C.edges : Multiset (Sym2 V)).map (edgeSwap u v S)) P' := by
  obtain ⟨ps, hc, hp⟩ := family_pairs hne P
  have bound (x : V) : (pins ps).count x ≤ 2 := by
    rw [hc, incidence]
    have h₁ := nodup_iff_count_le_one.mp pack s(u,x)
    have h₂ := nodup_iff_count_le_one.mp pack s(v,x)
    split <;> omega
  obtain ⟨z, hzw, hz, S, comp, ends⟩ := select_from_list ps bound w ((hc w).trans hw)
  obtain ⟨P', hl, he, related⟩ := hp S _ (edgeSwap_rule u v S) comp
  refine ⟨z, hzw, (hc z).symm.trans hz, P', ?_, hl, he.trans ?_, S, related⟩
  · rw [he, nodup_map_iff_of_injective (edgeSwap_involutive u v S).injective]
    exact pack
  · apply equal_swap_image _ pack
    intro x hx
    simpa using ends x ((hc x).trans hx)

end OMA.AlspachSwitch
end

/- BHPSwitch_LeaveSwitch -/
section
namespace OMA.AlspachSwitch

open Multiset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev allEdges (V : Type*) [Fintype V] [DecidableEq V] : Multiset (Sym2 V) :=
  (completeGraph V).edgeFinset.val

theorem full_count (a b : V) :
    (allEdges V).count s(a,b) = if a = b then 0 else 1 := by
  by_cases h : a = b
  · simp [allEdges, h]
  · rw [if_neg h]
    exact nodup_iff_count_eq_one.mp (completeGraph V).edgeFinset.nodup _ (mem_edgeFinset.mpr h)

theorem full_swap (u v : V) (S : Set V) : (allEdges V).map (edgeSwap u v S) = allEdges V := by
  classical
  apply Multiset.ext.mpr
  intro e
  rw [switch_count]
  induction e using Sym2.ind with
  | h a b =>
    rw [edgeSwap]
    split
    · simp [Sym2.map_mk, full_count]
    · rfl

end OMA.AlspachSwitch
end

/- SwitchEquivalence -/
section
namespace BHP
open SimpleGraph Multiset OMA.AlspachSwitch

def CycleAgreesOn {V : Type*} (U : Set V) (C D : Cycle (completeGraph V)) : Prop :=
  C.length = D.length ∧
  (∀ x ∈ U, x ∈ C.walk.support ↔ x ∈ D.walk.support) ∧
  (∀ x ∈ U, ∀ y ∈ U, s(x,y) ∈ C.edges ↔ s(x,y) ∈ D.edges)

private theorem vertex_preserved {V : Type*} [DecidableEq V] {u v x : V}
    (hx : Outside u v x) (S : Set V) (e : Sym2 V) : x ∈ edgeSwap u v S e ↔ x ∈ e := by
  classical
  rw [edgeSwap]
  split
  · rw [Sym2.mem_map]
    constructor
    · rintro ⟨y,hy,h⟩
      have fix := Equiv.swap_apply_of_ne_of_ne hx.1 hx.2
      exact (Equiv.swap u v).injective (h.trans fix.symm) ▸ hy
    · exact fun h => ⟨x,h,Equiv.swap_apply_of_ne_of_ne hx.1 hx.2⟩
  · rfl

theorem switched_cycle_agrees {V : Type*} [DecidableEq V] {u v : V} (S : Set V)
    (C D : Cycle (completeGraph V)) (hl : D.length = C.length)
    (he : (D.edges : Multiset (Sym2 V)) = (C.edges : Multiset (Sym2 V)).map (edgeSwap u v S)) :
    CycleAgreesOn {t | Outside u v t} C D := by
  refine ⟨hl.symm,?_,?_⟩
  · intro x hx
    rw [Walk.mem_support_iff_exists_mem_edges_of_not_nil C.isCycle.not_nil,
      Walk.mem_support_iff_exists_mem_edges_of_not_nil D.isCycle.not_nil]
    change (∃ e ∈ (C.edges : Multiset (Sym2 V)), x ∈ e) ↔ ∃ e ∈ (D.edges : Multiset (Sym2 V)), x ∈ e
    rw [he]
    constructor
    · rintro ⟨e,em,xe⟩
      exact ⟨_,mem_map_of_mem _ em,(vertex_preserved hx S e).mpr xe⟩
    · rintro ⟨e,em,xe⟩
      obtain ⟨i,hi,rfl⟩ := mem_map.mp em
      exact ⟨i,hi,(vertex_preserved hx S i).mp xe⟩
  · intro x hx y hy
    change s(x,y) ∈ (C.edges : Multiset (Sym2 V)) ↔ s(x,y) ∈ (D.edges : Multiset (Sym2 V))
    rw [he]
    have fix := (edgeSwap_rule u v S).fixed x y (.inl ⟨hx,hy⟩)
    constructor
    · intro h
      exact fix ▸ mem_map_of_mem _ h
    · intro h
      obtain ⟨e,he',eq⟩ := mem_map.mp h
      exact (edgeSwap_involutive u v S).injective (eq.trans fix.symm) ▸ he'

def CycleTrace {V : Type*} [DecidableEq V] (u v : V) (C D : SimpleGraph.Cycle (completeGraph V)) :=
  CycleAgreesOn {t | Outside u v t} C D ∧
  ∀ e ∈ D.edges, e ∈ C.edges ∨ e.map (Equiv.swap u v) ∈ C.edges

theorem switched_cycle_trace {V : Type*} [DecidableEq V] {u v : V} (S : Set V)
    (C D : SimpleGraph.Cycle (completeGraph V)) (hl : D.length = C.length)
    (he : (D.edges : Multiset (Sym2 V)) = (C.edges : Multiset (Sym2 V)).map (edgeSwap u v S)) :
    CycleTrace u v C D := by
  classical
  refine ⟨switched_cycle_agrees S C D hl he,?_⟩
  intro e hm
  change e ∈ (D.edges : Multiset (Sym2 V)) at hm
  rw [he] at hm
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hm
  rw [edgeSwap]
  split
  · right
    induction a using Sym2.ind with
    | h x y => simpa using ha
  · exact Or.inl ha

theorem packing_switch_equivalent {V : Type*} [Fintype V] [DecidableEq V] {u v : V}
    (hne : u ≠ v) (P : Family V) (pack : (covered P).Nodup) (w : V)
    (hw : incidence u v w (covered P) = 1) :
    ∃ z, z ≠ w ∧ incidence u v z (covered P) = 1 ∧ ∃ Q : Family V,
      (covered Q).Nodup ∧ covered Q = (covered P).map (edgeSwap u v {w,z}) ∧
      P.Rel (CycleTrace u v) Q := by
  obtain ⟨z,ne,hi,Q,nd,_,eQ,S,rel⟩ := packing_switch_tracked hne P pack w hw
  refine ⟨z,ne,hi,Q,nd,eQ,?_⟩
  exact rel.mono (fun _ _ _ _ step => switched_cycle_trace S _ _ step.1 step.2)

end BHP
end

/- MatchingSwitch -/
section
namespace BHP
open SimpleGraph Multiset OMA.AlspachSwitch

variable {V : Type*} [DecidableEq V]

private theorem matching_pairs (u v : V) (M : Multiset (Sym2 V)) (mate : V → V)
    (inv : Function.Involutive mate) (free : ∀ a, mate a ≠ a)
    (edge : ∀ a b, M.count s(a,b) = if mate a = b then 1 else 0) :
    ∃ ps : List (V × V), (∀ t, (pins ps).count t = incidence u v t M) ∧
      ∀ S, compatible S ps →
        M.map (edgeSwap u v S) = M ∨ M.map (edgeSwap u v S) = M.map (Sym2.map (Equiv.swap u v)) := by
  classical
  let ps : List (V × V) := if mate u = v then [] else [(mate u,mate v)]
  have symm : mate u = v ↔ mate v = u := ⟨fun h => h ▸ inv u, fun h => h ▸ inv v⟩
  refine ⟨ps,?_,?_⟩
  · intro t
    by_cases h : mate u = v
    · simp [ps,h,pins,incidence,edge,symm.mp h,Outside]
      grind
    · have h' := mt symm.mpr h
      by_cases ht : Outside u v t
      · by_cases hu : mate u = t <;> by_cases hv : mate v = t <;> simp [ps,h,pins,incidence,ht,edge,hu,hv,ht.2]
      · unfold Outside at ht
        have hu := free u
        have hv := free v
        rcases (show t = u ∨ t = v by tauto) with rfl|rfl <;>
          simp [ps,h,pins,incidence,Outside,h',hu,hv]
  · intro S comp
    have agree : mate u ≠ v → (mate u ∈ S ↔ mate v ∈ S) := by
      intro h
      exact comp (mate u,mate v) (by simp [ps,h])
    let on := mate u ∈ S ∧ mate u ≠ v
    let perm : V ≃ V := if on then Equiv.swap u v else Equiv.refl V
    have cross (a x : V) (ha : a = u ∨ a = v) (hx : Outside u v x) (hm : s(a,x) ∈ M) :
        edgeSwap u v S s(a,x) = s(perm a,perm x) := by
      have hc := count_pos.mpr hm
      rw [edge] at hc
      have m : mate a = x := by split at hc <;> simp_all
      have h : mate u ≠ v := by rcases ha with rfl|rfl <;> grind [Outside]
      have iffS : x ∈ S ↔ on := by
        rcases ha with rfl|rfl <;> subst x <;> simp [on,h,agree h]
      have px : perm x = x := by
        dsimp [perm]; split <;> simp [Equiv.swap_apply_of_ne_of_ne hx.1 hx.2]
      rw [px]
      by_cases hon : on
      · rw [(edgeSwap_rule u v S).flip a x ha hx (iffS.mpr hon)]
        simp [perm,hon]
      · rw [(edgeSwap_rule u v S).keep a x ha hx (mt iffS.mp hon)]
        simp [perm,hon]
    have mapped : M.map (edgeSwap u v S) = M.map (Sym2.map perm) := by
      apply Multiset.map_congr rfl
      intro e hm
      induction e using Sym2.ind with
      | h a b =>
        rw [Sym2.map_mk]
        by_cases ha : Outside u v a <;> by_cases hb : Outside u v b
        · rw [(edgeSwap_rule ..).fixed _ _ (.inl ⟨ha,hb⟩)]
          dsimp [perm]; split <;> simp [Equiv.swap_apply_of_ne_of_ne ha.1 ha.2,
            Equiv.swap_apply_of_ne_of_ne hb.1 hb.2]
        · rw [Sym2.eq_swap (a := a)] at hm ⊢
          rw [Sym2.eq_swap (a := perm a)]
          exact cross b a (by unfold Outside at hb; tauto) ha hm
        · exact cross a b (by unfold Outside at ha; tauto) hb hm
        · have aa : a = u ∨ a = v := by unfold Outside at ha; tauto
          have bb : b = u ∨ b = v := by unfold Outside at hb; tauto
          rw [(edgeSwap_rule ..).fixed _ _ (.inr ⟨aa,bb⟩)]
          have ne : a ≠ b := by
            rintro rfl
            have := count_pos.mpr hm
            simp [edge,free] at this
          by_cases hon : on <;> rcases aa with rfl|rfl <;> rcases bb with rfl|rfl <;>
            simp_all [perm]
    by_cases h : on
    · exact Or.inr (by simpa [perm,h] using mapped)
    · exact Or.inl (by simpa [perm,h] using mapped)

theorem packing_switch_with_matching [Fintype V] {u v : V} (hne : u ≠ v) (P : Family V)
    (M : Multiset (Sym2 V)) (mate : V → V) (inv : Function.Involutive mate)
    (free : ∀ a, mate a ≠ a) (edge : ∀ a b, M.count s(a,b) = if mate a = b then 1 else 0)
    (nd : (covered P + M).Nodup) (w : V) (hw : incidence u v w (covered P + M) = 1) :
    ∃ z, z ≠ w ∧ incidence u v z (covered P + M) = 1 ∧ ∃ Q N,
      P.Rel (CycleTrace u v) Q ∧
      (N = M ∨ N = M.map (Sym2.map (Equiv.swap u v))) ∧
      covered Q + N = (covered P + M).map (edgeSwap u v {w,z}) := by
  obtain ⟨cs,hc,changeC⟩ := family_pairs hne P
  obtain ⟨ms,hm,changeM⟩ := matching_pairs u v M mate inv free edge
  have counts (t) : (pins (cs ++ ms)).count t = incidence u v t (covered P + M) := by
    rw [incidence_add, ← hc, ← hm]
    simp [pins]
  have bound (t) : (pins (cs ++ ms)).count t ≤ 2 := by
    rw [counts,incidence]
    have h₁ := nodup_iff_count_le_one.mp nd s(u,t)
    have h₂ := nodup_iff_count_le_one.mp nd s(v,t)
    split <;> omega
  obtain ⟨z,zw,hz,S,comp,ends⟩ := select_from_list _ bound w ((counts w).trans hw)
  obtain ⟨Q,_,eq,rel⟩ := changeC S _ (edgeSwap_rule ..)
    (fun p hp => comp p (List.mem_append_left _ hp))
  refine ⟨z,zw,(counts z).symm.trans hz,Q,M.map (edgeSwap u v S),
    rel.mono (fun _ _ _ _ h => switched_cycle_trace S _ _ h.1 h.2),
    changeM S (fun p hp => comp p (List.mem_append_right _ hp)),?_⟩
  rw [eq, ← Multiset.map_add]
  apply equal_swap_image _ nd
  intro t ht
  simpa using ends t ((counts t).trans ht)

end BHP
end

/- MixedLeaveSwitch -/
section
namespace BHP
open Multiset SimpleGraph OMA.AlspachSwitch

variable {V : Type*} [DecidableEq V]

def MatchingOrEmpty (M : Multiset (Sym2 V)) : Prop :=
  M = 0 ∨ ∃ mate : V → V, Function.Involutive mate ∧ (∀ a, mate a ≠ a) ∧
    ∀ a b, M.count s(a,b) = if mate a = b then 1 else 0

theorem switch_mixed_leave [Fintype V] {u v : V} (hne : u ≠ v) (P : Family V)
    (M E : Multiset (Sym2 V)) (matchOK : MatchingOrEmpty M)
    (full : (covered P + M) + E = allEdges V) (w : V) (hw : incidence u v w E = 1) :
    ∃ z, z ≠ w ∧ incidence u v z E = 1 ∧ ∃ Q N,
      Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      P.Rel (CycleTrace u v) Q ∧
      (N = M ∨ N = M.map (Sym2.map (Equiv.swap u v))) ∧
      (covered Q + N) + E.map (edgeSwap u v {w,z}) = allEdges V := by
  have nd : (covered P + M).Nodup :=
    nodup_of_le (show covered P + M ≤ allEdges V by rw [← full]; exact Multiset.le_add_right ..)
      (completeGraph V).edgeFinset.nodup
  have diff (x) : incidence u v x E = 1 ↔ incidence u v x (covered P + M) = 1 := by
    by_cases hx : Outside u v x
    · have h := congrArg (incidence u v x) full
      rw [incidence_add] at h
      have ht : incidence u v x (allEdges V) = 2 := by
        simp [incidence,hx,full_count,Ne.symm hx.1,Ne.symm hx.2]
      omega
    · simp [incidence,hx]
  have chooseSwitch : ∃ z, z ≠ w ∧ incidence u v z (covered P + M) = 1 ∧ ∃ Q N,
      P.Rel (CycleTrace u v) Q ∧
      (N = M ∨ N = M.map (Sym2.map (Equiv.swap u v))) ∧
      covered Q + N = (covered P + M).map (edgeSwap u v {w,z}) := by
    rcases matchOK with rfl|⟨m,inv,free,edge⟩
    · simp only [add_zero,Multiset.map_zero,or_self] at nd diff ⊢
      obtain ⟨z,zw,hz,Q,_,eq,rel⟩ := packing_switch_equivalent hne P nd w ((diff w).mp hw)
      exact ⟨z,zw,hz,Q,0,rel,rfl,by simpa using eq⟩
    · exact packing_switch_with_matching hne P M m inv free edge nd w ((diff w).mp hw)
  obtain ⟨z,hz,hi,Q,N,rel,hm,eq⟩ := chooseSwitch
  have lengths {A B : Family V} (h : A.Rel (CycleTrace u v) B) :
      B.map SimpleGraph.Cycle.length = A.map SimpleGraph.Cycle.length := by
    induction h with
    | zero => rfl
    | cons a _ ih => simp only [map_cons,a.1.1,ih]
  exact ⟨z,hz,(diff z).mpr hi,Q,N,lengths rel,rel,hm,
    by rw [eq,← Multiset.map_add,full,full_swap]⟩

end BHP
end

/- BHPSwitch_PairMap -/
section
namespace OMA.AlspachSwitch

open Multiset

def pairSwitch {V : Type*} [DecidableEq V] (u v w z : V) : Sym2 V → Sym2 V :=
  Sym2.lift ⟨fun a b =>
    if a = w ∨ a = z ∨ b = w ∨ b = z then s(Equiv.swap u v a, Equiv.swap u v b) else s(a,b),
    fun a b => by
      dsimp only
      by_cases h : a = w ∨ a = z ∨ b = w ∨ b = z
      · rw [if_pos h, if_pos (by tauto), Sym2.eq_swap]
      · rw [if_neg h, if_neg (by tauto), Sym2.eq_swap]⟩

theorem pairSwitch_embed {V W : Type*} [DecidableEq V] [DecidableEq W] (f : V ↪ W)
    (u v w z : V) (E : Multiset (Sym2 V)) :
    (E.map (Sym2.map f)).map (pairSwitch (f u) (f v) (f w) (f z)) =
      (E.map (pairSwitch u v w z)).map (Sym2.map f) := by
  have natural (x : V) : (Equiv.swap (f u) (f v)) (f x) = f (Equiv.swap u v x) := by
    by_cases hx : x = u <;> by_cases hy : x = v <;> simp [Equiv.swap_apply_def, hx, hy, f.injective.eq_iff]
  simp only [Multiset.map_map]
  apply Multiset.map_congr rfl
  intro e _
  induction e using Sym2.ind with
  | h a b =>
    simp only [Function.comp_apply, Sym2.map_mk, pairSwitch, Sym2.lift_mk,
      f.injective.eq_iff]
    split <;> simp [natural]

end OMA.AlspachSwitch
end

/- BHPSwitch_EmbeddedSwitch -/
section
namespace OMA.AlspachSwitch

open Multiset SimpleGraph

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

theorem incidence_embed (f : V ↪ W) (u v x : V) (E : Multiset (Sym2 V)) :
    incidence (f u) (f v) (f x) (E.map (Sym2.map f)) = incidence u v x E := by
  have out : Outside (f u) (f v) (f x) ↔ Outside u v x := by
    simp [Outside]
  unfold incidence
  simp only [out]
  split <;> try rfl
  exact congrArg₂ (· + ·)
    (count_map_eq_count' _ E (Sym2.map.injective f.injective) s(u,x))
    (count_map_eq_count' _ E (Sym2.map.injective f.injective) s(v,x))

omit [DecidableEq V] in
theorem no_incidence_off_image (f : V ↪ W) (u v : V) (x : W) (hx : x ∉ Set.range f)
    (E : Multiset (Sym2 V)) :
    incidence (f u) (f v) x (E.map (Sym2.map f)) = 0 := by
  have no (a : V) : s(f a,x) ∉ E.map (Sym2.map f) := by
    rintro h
    obtain ⟨e, _, he⟩ := Multiset.mem_map.mp h
    have hm : x ∈ e.map f := he ▸ Sym2.mem_mk_right ..
    obtain ⟨b, _, e⟩ := Sym2.mem_map.mp hm
    exact hx ⟨b,e⟩
  simp [incidence, count_eq_zero_of_notMem (no u), count_eq_zero_of_notMem (no v)]

theorem pairSwitch_eq {u v w z : V} (hw : Outside u v w) (hz : Outside u v z) :
    edgeSwap u v {w,z} = pairSwitch u v w z := by
  funext e
  induction e using Sym2.ind with
  | h a b =>
    simp only [edgeSwap, Sym2.mem_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      pairSwitch, Sym2.lift_mk, Sym2.map_mk]
    split <;> split <;> first | rfl | grind

end OMA.AlspachSwitch
end

/- EmbeddedMatchingSwitch -/
section
namespace BHP
open Multiset SimpleGraph OMA.AlspachSwitch
variable {V W : Type*} [DecidableEq V] [DecidableEq W]

theorem embedded_mixed_switch [Fintype W] (f : V ↪ W) (u v w : V) (hne : u ≠ v)
    (E : Multiset (Sym2 V)) (hw : incidence u v w E = 1) (D : Multiset (Sym2 W))
    (clear : ∀ t, incidence (f u) (f v) t D = 0)
    (fixed : ∀ S, D.map (edgeSwap (f u) (f v) S) = D)
    (P : Family W) (M : Multiset (Sym2 W)) (hm : MatchingOrEmpty M)
    (full : (covered P + M) + (E.map (Sym2.map f) + D) = allEdges W) :
    ∃ z, z ≠ w ∧ incidence u v z E = 1 ∧ ∃ (P' : Family W) (N : Multiset (Sym2 W)),
      (N = M ∨ N = M.map (Sym2.map (Equiv.swap (f u) (f v)))) ∧
      P.Rel (CycleTrace (f u) (f v)) P' ∧
      P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      (covered P' + N) + ((E.map (pairSwitch u v w z)).map (Sym2.map f) + D) = allEdges W := by
  have h (t : V) : incidence (f u) (f v) (f t) (E.map (Sym2.map f) + D) = incidence u v t E := by
    rw [incidence_add, clear, incidence_embed, Nat.add_zero]
  obtain ⟨x, hne', hx, P', N, hl, rel, hN, hf⟩ := switch_mixed_leave (fun e => hne (f.injective e)) P M _ hm full (f w)
    ((h w).trans hw)
  have inside : x ∈ Set.range f := by
    by_contra off
    rw [incidence_add, clear, no_incidence_off_image f u v x off E] at hx
    omega
  obtain ⟨z, rfl⟩ := inside
  have hz := (h z).symm.trans hx
  have out (t : V) (ht : incidence u v t E = 1) : Outside (f u) (f v) (f t) := by
    have base : Outside u v t := by
      by_contra bad
      simp [incidence, bad] at ht
    exact ⟨fun e => base.1 (f.injective e), fun e => base.2 (f.injective e)⟩
  refine ⟨z, fun e => hne' (congrArg f e), hz, P', N, hN, rel, hl, ?_⟩
  rwa [Multiset.map_add, fixed, pairSwitch_eq (out w hw) (out z hz), pairSwitch_embed] at hf

end BHP
end

/- RestoreMatching -/
section
namespace BHP
open SimpleGraph Multiset OMA.AlspachSwitch

theorem restore_matching {V : Type*} [Fintype V] [DecidableEq V] (g : V ≃ V)
    (M N : Multiset (Sym2 V)) (C : Family V) (hn : N = M ∨ N = M.map (Sym2.map g))
    (full : covered C + N = allEdges V) :
    ∃ D : Family V, covered D + M = allEdges V ∧
      D.map SimpleGraph.Cycle.length = C.map SimpleGraph.Cycle.length := by
  rcases hn with rfl|rfl
  · exact ⟨C,full,rfl⟩
  let f : completeGraph V →g completeGraph V := ⟨g.symm,fun h => g.symm.injective.ne h⟩
  have inj : Function.Injective f := g.symm.injective
  let lift (c : SimpleGraph.Cycle (completeGraph V)) : SimpleGraph.Cycle (completeGraph V) :=
    ⟨f c.base,c.walk.map f,(Walk.isCycle_map_iff_of_injective inj).mpr c.isCycle⟩
  have lengths : (C.map lift).map SimpleGraph.Cycle.length = C.map SimpleGraph.Cycle.length := by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun c _ => Walk.length_map f c.walk
  have cov (P : Family V) : covered (P.map lift) =
      (covered P).map (Sym2.map g.symm) := by
    induction P using Multiset.induction_on with
    | empty => simp [covered]
    | cons c P ih =>
      rw [map_cons,show covered (lift c ::ₘ _) = _ from cons_bind ..,
        show covered (c ::ₘ P) = _ from cons_bind ..,Multiset.map_add]
      change _ + covered (P.map lift) = _ + (covered P).map _
      rw [← ih]
      exact congrArg (· + covered (P.map lift))
        (congrArg (fun l : List (Sym2 V) => (l : Multiset (Sym2 V))) (Walk.edges_map f c.walk))
  refine ⟨_,?_,lengths⟩
  rw [cov]
  have cancel : (M.map (Sym2.map g)).map (Sym2.map g.symm) = M := by
    rw [Multiset.map_map]
    simp [Sym2.map_map]
  rw [← cancel,← Multiset.map_add,full]
  apply Multiset.ext.mpr
  intro e
  induction e using Sym2.ind with
  | h a b =>
    have eq : Sym2.map g.symm s(g a,g b) = s(a,b) := by simp
    rw [← eq,count_map_eq_count' _ _ (Sym2.map.injective g.symm.injective),eq,full_count,full_count]
    simp

end BHP
end

/- CycleAssembly -/
section
namespace BHP
open SimpleGraph AlspachConjecture
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

def liftCycle (f : G →g H) (hf : Function.Injective f) (c : Cycle G) : Cycle H where
  base := f c.base
  walk := c.walk.map f
  isCycle := (Walk.isCycle_map_iff_of_injective hf).mpr c.isCycle

theorem lengths_lift (f : G →g H) (hf : Function.Injective f) (C : Multiset (Cycle G)) :
    lengths (C.map (liftCycle f hf)) = lengths C := by
  unfold lengths
  rw [Multiset.map_map]
  exact Multiset.map_congr rfl fun c _ => Walk.length_map f c.walk

open Classical in
noncomputable def coverage (C : Multiset (Cycle G)) (e : Sym2 V) : ℕ :=
  (C.filter fun c => e ∈ c.edges).card

theorem change_decomposition_instances {f₁ f₂ : Fintype V} {d₁ d₂ : DecidableEq V}
    {r₁ r₂ : DecidableRel G.Adj} {C : Multiset (Cycle G)}
    (h : @IsCycleDecomposition V f₁ d₁ G r₁ C) : @IsCycleDecomposition V f₂ d₂ G r₂ C := by
  have hf : f₂ = f₁ := Subsingleton.elim _ _
  have hd : d₂ = d₁ := Subsingleton.elim _ _
  have hr : r₂ = r₁ := Subsingleton.elim _ _
  subst f₂ d₂ r₂
  exact h

theorem decomposition_iff_coverage [Fintype V] [dv : DecidableEq V] [DecidableRel G.Adj]
    (C : Multiset (Cycle G)) : IsCycleDecomposition G C ↔
      ∀ e ∈ G.edgeFinset, coverage C e = 1 := by
  have h : dv = (fun x y => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  subst dv
  rfl

open Classical in
theorem coverage_cons (c : Cycle G) (C : Multiset (Cycle G)) (e : Sym2 V) :
    coverage (c ::ₘ C) e = (if e ∈ c.edges then 1 else 0) + coverage C e := by
  classical
  by_cases h : e ∈ c.edges <;> simp [coverage, h, Nat.add_comm]

end BHP
end

/- Difference -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams

variable {n : ℕ} [NeZero n] {S : Finset ℕ}

def Short (n : ℕ) (S : Finset ℕ) : Prop := ∀ d ∈ S, 0 < d ∧ 2*d < n

def stepEdge (p : Fin n) (d : ℕ) : Sym2 (Fin n) := s(p, p + (d : Fin n))

theorem step_unique {p q : Fin n} {d f : ℕ} (hd : 0 < d ∧ 2*d < n)
    (hf : 0 < f ∧ 2*f < n) (he : stepEdge p d = stepEdge q f) : p = q ∧ d = f := by
  rcases Sym2.eq_iff.mp he with ⟨rfl,h⟩ | ⟨h,h'⟩
  · have hc := congrArg Fin.val (add_left_cancel h)
    simp only [Fin.val_natCast, Nat.mod_eq_of_lt (show d < n by omega),
      Nat.mod_eq_of_lt (show f < n by omega)] at hc
    exact ⟨rfl,hc⟩
  · have hz : ((f+d : ℕ) : Fin n) = 0 := by
      push_cast
      rw [h, add_assoc] at h'
      exact add_left_cancel (h'.trans (add_zero q).symm)
    have hz' := congrArg Fin.val hz
    simp only [Fin.val_natCast, Nat.mod_eq_of_lt (show f+d < n by omega), Fin.val_zero] at hz'
    omega

theorem circulant_edge_iff (short : Short n S) (e : Sym2 (Fin n)) :
    e ∈ (Circulant n S).edgeSet ↔ ∃ d ∈ S, ∃ p : Fin n, e = stepEdge p d := by
  induction e using Sym2.ind with
  | h a b =>
    change (a ≠ b ∧ ((a-b).val ∈ S ∨ (b-a).val ∈ S)) ↔ _
    constructor
    · rintro ⟨_,hab|hba⟩
      · exact ⟨_,hab,b,by simp [stepEdge]⟩
      · exact ⟨_,hba,a,by simp [stepEdge]⟩
    · rintro ⟨d,hd,p,he⟩
      obtain ⟨dp,db⟩ := short d hd
      have val : ((d : Fin n)).val = d := Nat.mod_eq_of_lt (by omega)
      have nz : (d : Fin n) ≠ 0 := by intro hz; rw [hz] at val; simp at val; omega
      rcases Sym2.eq_iff.mp he with ⟨ha,hb⟩|⟨ha,hb⟩ <;> subst a <;> subst b <;> simp_all

end TwoHams
end

/- EmbeddedCycles -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

theorem realizes_map {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (f : V ↪ W) {G : SimpleGraph V} {m : Multiset ℕ} (h : Realizes G m) :
    Realizes (G.map f) m := by
  classical
  let hom := (Embedding.map f G).toHom
  let move (c : Cycle G) : Cycle (G.map f) :=
    ⟨f c.base,c.walk.map hom,c.isCycle.map f.injective⟩
  have edge (c : Cycle G) (e : Sym2 V) :
      f.sym2Map e ∈ (move c).edges ↔ e ∈ c.edges := by
    change _ ∈ (c.walk.map hom).edges ↔ _
    rw [Walk.edges_map,List.mem_map]
    exact ⟨fun ⟨d,hd,eq⟩ => f.sym2Map.injective eq ▸ hd,fun he => ⟨_,he,rfl⟩⟩
  obtain ⟨C,dec,rfl⟩ := h
  refine ⟨C.map move,?_,?_⟩
  · intro e he
    have mem : e ∈ (G.map f).edgeSet := by
      apply mem_edgeFinset.mp
      convert he using 0
      congr!
    rw [edgeSet_map] at mem
    obtain ⟨d,hd,rfl⟩ := mem
    rw [Multiset.filter_map,Multiset.card_map]
    simpa only [Function.comp_def,edge] using dec d (mem_edgeFinset.mpr hd)
  · change Multiset.map _ (Multiset.map move C) = Multiset.map _ C
    rw [Multiset.map_map]
    exact congrArg (fun g => Multiset.map g C) (funext fun c => c.walk.length_map hom)

end TwoHams
end

/- Tables -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

namespace Table

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def follow (u b : V) : List V → Option (G.Walk u b)
  | [] => if h : G.Adj u b then some (.cons h .nil) else none
  | v :: vs => if h : G.Adj u v then (follow v b vs).map (.cons h) else none

def cycle? : List V → Option (Cycle G)
  | [] => none
  | b :: vs => do
    let p ← follow G b b vs
    if h : p.edges.Nodup ∧ ¬ p.Nil ∧ p.support.tail.Nodup then
      return ⟨b,p,by rw [Walk.isCycle_def, Walk.isTrail_def]; simpa only [ne_eq, Walk.eq_nil_iff_nil] using h⟩
    else none

def cycles (rows : List (List V)) := rows.filterMap (cycle? G)

theorem realizes [Fintype V] (rows : List (List V)) (m : Multiset ℕ)
    (coverage : ∀ x y, G.Adj x y →
      ((cycles G rows).filter fun c => decide (s(x,y) ∈ c.edges)).length = 1)
    (sizes : ((cycles G rows).map SimpleGraph.Cycle.length : Multiset ℕ) = m) : Realizes G m := by
  have hc : IsCycleDecomposition G (cycles G rows : Multiset _) := by
    intro e he
    induction e using Sym2.ind with
    | h x y => exact coverage x y (mem_edgeFinset.mp he)
  unfold Realizes
  refine ⟨(cycles G rows : Multiset (Cycle G)), ?_, ?_⟩
  · convert hc using 0
    congr!
  · simpa only [lengths, Multiset.map_coe] using sizes

end Table

end TwoHams
end

/- JGraph -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams.JGraph

variable {n : ℕ} [NeZero n] {S : Finset ℕ}

def cell (n : ℕ) [NeZero n] (o : ℕ → ℕ) (i d : ℕ) :=
  stepEdge ((i + o d : ℕ) : Fin n) d

def block (n : ℕ) [NeZero n] (S : Finset ℕ) (o : ℕ → ℕ) (a t : ℕ) :
    SimpleGraph (Fin n) :=
  fromEdgeSet {e | ∃ i d, a ≤ i ∧ i < a+t ∧ d ∈ S ∧ e = cell n o i d}

theorem mem_block (hs : Short n S) (o : ℕ → ℕ) (a t : ℕ) (e) :
    e ∈ (block n S o a t).edgeSet ↔
    ∃ i d, a ≤ i ∧ i < a+t ∧ d ∈ S ∧ e = cell n o i d := by
  rw [block,edgeSet_fromEdgeSet]
  refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
  obtain ⟨i,d,_,_,hd,rfl⟩ := h
  have he := (circulant_edge_iff hs (cell n o i d)).mpr ⟨d,hd,_,rfl⟩
  exact (Circulant n S).not_isDiag_of_mem_edgeSet he

theorem full (hs : Short n S) (o : ℕ → ℕ) :
    block n S o 0 n = Circulant n S := by
  apply edgeSet_inj.mp
  ext e
  rw [mem_block hs,circulant_edge_iff hs]
  constructor
  · rintro ⟨i,d,_,_,hd,rfl⟩
    exact ⟨d,hd,_,rfl⟩
  · rintro ⟨d,hd,p,rfl⟩
    let i := p - (o d : Fin n)
    refine ⟨i.val,d,Nat.zero_le _,by simp,hd,?_⟩
    simp [cell,i]

theorem split_block (hs : Short n S) (o : ℕ → ℕ) {a t u : ℕ} (room : a+t+u ≤ n) :
    block n S o a (t+u) = block n S o a t ⊔ block n S o (a+t) u ∧
    Disjoint (block n S o a t).edgeSet (block n S o (a+t) u).edgeSet := by
  constructor
  · apply edgeSet_inj.mp
    ext e
    simp only [edgeSet_sup,Set.mem_union,mem_block hs]
    constructor
    · rintro ⟨i,d,lo,hi,hd,h⟩
      by_cases c : i < a+t
      · exact Or.inl ⟨i,d,lo,c,hd,h⟩
      · exact Or.inr ⟨i,d,by omega,by omega,hd,h⟩
    · rintro (⟨i,d,lo,hi,hd,h⟩|⟨i,d,lo,hi,hd,h⟩) <;>
        exact ⟨i,d,by omega,by omega,hd,h⟩
  · apply Set.disjoint_left.mpr
    intro e h₁ h₂
    obtain ⟨j,f,jl,jh,hf,eq'⟩ := (mem_block hs o a t e).mp h₁
    obtain ⟨i,d,il,ih,hd,eq⟩ := (mem_block hs o (a+t) u e).mp h₂
    obtain ⟨p,rfl⟩ := step_unique (hs _ hd) (hs _ hf) (eq.symm.trans eq')
    push_cast at p
    have v := congrArg Fin.val (add_right_cancel p)
    simp only [Fin.val_natCast,Nat.mod_eq_of_lt (show i<n by omega),
      Nat.mod_eq_of_lt (show j<n by omega)] at v
    omega

theorem concat (hs : Short n S) (o : ℕ → ℕ) {a t u : ℕ}
    (room : a+t+u ≤ n) {m r : Multiset ℕ}
    (left : Realizes (block n S o a t) m)
    (right : Realizes (block n S o (a+t) u) r) :
    Realizes (block n S o a (t+u)) (m+r) := by
  obtain ⟨eq,dis⟩ := split_block hs o room
  rw [eq]
  apply join le_sup_left le_sup_right _ left right
  intro e he
  rw [edgeSet_sup,Set.mem_union] at he
  exact ⟨fun h₂ h₁ => Set.disjoint_left.mp dis h₁ h₂,he.resolve_left⟩

def forward (S : Finset ℕ) (o : ℕ → ℕ) (t x y : ℕ) : Prop :=
  x < y ∧ y-x ∈ S ∧ o (y-x) ≤ x ∧ x < t+o (y-x)

instance (S : Finset ℕ) (o : ℕ → ℕ) (t x y : ℕ) : Decidable (forward S o t x y) := by
  unfold forward; infer_instance

def window (k : ℕ) (S : Finset ℕ) (o : ℕ → ℕ) (t : ℕ) : SimpleGraph (Fin k) where
  Adj x y := forward S o t x.val y.val ∨ forward S o t y.val x.val
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun _ h => by rcases h with h|h <;> exact (lt_irrefl _ h.1)⟩

instance (k : ℕ) (S : Finset ℕ) (o : ℕ → ℕ) (t : ℕ) : DecidableRel (window k S o t).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

def windowEmbedding {k n : ℕ} [NeZero n] (a : ℕ) (hk : k≤n) : Fin k ↪ Fin n := {
    toFun x := (a : Fin n) + (x.val : Fin n)
    inj' := by
      intro x y eq
      have v := congrArg Fin.val (add_left_cancel eq)
      simpa only [Fin.val_natCast,Nat.mod_eq_of_lt (x.isLt.trans_le hk),
        Nat.mod_eq_of_lt (y.isLt.trans_le hk),Fin.val_inj] using v }

theorem map_window (hs : Short n S) (o : ℕ → ℕ) {k t : ℕ} (hk : k ≤ n)
    (bound : ∀ d ∈ S, t + o d + d ≤ k) (a : ℕ) :
    (window k S o t).map (windowEmbedding a hk) = block n S o a t := by
  let f := windowEmbedding a hk
  change (window k S o t).map f = _
  apply edgeSet_inj.mp
  ext e
  rw [edgeSet_map,Set.mem_image,mem_block hs]
  have next (x y : Fin k) (d : ℕ) (eq : x.val+d=y.val) :
      s(f x,f y) = stepEdge (f x) d := by
    change s((a:Fin n)+(x.val:Fin n),(a:Fin n)+(y.val:Fin n)) = s((a:Fin n)+(x.val:Fin n),((a:Fin n)+(x.val:Fin n))+(d:Fin n))
    rw [←eq,Nat.cast_add,add_assoc]
  have fwd (x y : Fin k) (hxy : forward S o t x.val y.val) :
      ∃ i d, a ≤ i ∧ i<a+t ∧ d∈S ∧ s(f x,f y) = cell n o i d := by
    let d := y.val-x.val
    obtain ⟨lt,hd,lo,hi⟩ := hxy
    refine ⟨a+(x.val-o d),d,by omega,by dsimp [d]; omega,hd,?_⟩
    rw [next x y d (by dsimp [d]; omega)]
    unfold cell
    congr 1
    change (a:Fin n)+(x.val:Fin n) = _
    rw [← Nat.cast_add]
    congr 1
    dsimp [d]
    omega
  constructor
  · rintro ⟨q,hq,rfl⟩
    induction q using Sym2.ind with
    | h x y =>
      rcases hq with hxy|hyx
      · exact fwd x y hxy
      · obtain ⟨i,d,lo,hi,hd,eq⟩ := fwd y x hyx
        exact ⟨i,d,lo,hi,hd,Sym2.eq_swap.trans eq⟩
  · rintro ⟨i,d,lo,hi,hd,rfl⟩
    have lim := bound d hd
    have pos := (hs d hd).1
    let x : Fin k := ⟨i-a+o d,by omega⟩
    let y : Fin k := ⟨x.val+d,by dsimp [x]; omega⟩
    refine ⟨s(x,y),Or.inl ?_,?_⟩
    · dsimp [forward,x,y]
      simpa only [Nat.add_sub_cancel_left] using
        (show i-a+o d < i-a+o d+d ∧ d∈S ∧ o d ≤ i-a+o d ∧ i-a+o d<t+o d from
          ⟨by omega,hd,by omega,by omega⟩)
    · change s(f x,f y) = _
      rw [next x y d rfl]
      unfold cell
      congr 1
      change (a:Fin n)+((i-a+o d : ℕ):Fin n) = _
      rw [← Nat.cast_add]
      congr 1
      omega

theorem place (hs : Short n S) (o : ℕ → ℕ) {k t : ℕ} (hk : k ≤ n)
    (bound : ∀ d ∈ S, t + o d + d ≤ k) (a : ℕ) {m : Multiset ℕ}
    (h : Realizes (window k S o t) m) : Realizes (block n S o a t) m := by
  exact map_window hs o hk bound a ▸ realizes_map (windowEmbedding a hk) h

end TwoHams.JGraph
end

/- JGraphPacking -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams.JGraph

variable {n : ℕ} [NeZero n] {S : Finset ℕ} {o : ℕ → ℕ}

def Pack (n : ℕ) [NeZero n] (S : Finset ℕ) (o : ℕ → ℕ) (t : ℕ) (m : Multiset ℕ) :=
  ∀ a, a+t ≤ n → Realizes (block n S o a t) m

theorem pack_zero (hs : Short n S) : Pack n S o 0 0 := by
  classical
  intro a _
  refine ⟨0,?_,rfl⟩
  intro e he
  have h := (mem_block hs o a 0 e).mp (mem_edgeFinset.mp he)
  obtain ⟨_,_,_,_,_,_⟩ := h
  omega

theorem Pack.add {t u : ℕ} {m r : Multiset ℕ} (h : Pack n S o t m)
    (g : Pack n S o u r) (hs : Short n S) : Pack n S o (t+u) (m+r) := by
  intro a room
  exact concat hs o (by omega) (h a (by omega)) (g (a+t) (by omega))

theorem parts_add (x y z i j k : ℕ) :
    parts (x+i) (y+j) (z+k) = parts x y z + parts i j k := by
  simp only [parts,rep,Multiset.replicate_add]
  ac_rfl

theorem pack_step {t x y z b i j k : ℕ} (hs : Short n S)
    (tile : Pack n S o b (parts i j k))
    (bg : b ≤ t) (ix : i ≤ x) (jy : j ≤ y) (kz : k ≤ z)
    (rest : Pack n S o (t-b) (parts (x-i) (y-j) (z-k))) :
    Pack n S o t (parts x y z) := by
  simpa only [←parts_add,Nat.sub_add_cancel bg,Nat.sub_add_cancel ix,
    Nat.sub_add_cancel jy,Nat.sub_add_cancel kz] using rest.add tile hs

structure ClosedTile where
  cells : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  rows : List (List ℕ)
  deriving DecidableEq

def ClosedTile.vertices (p : ClosedTile) (k : ℕ) [NeZero k] : List (List (Fin k)) :=
  p.rows.map (List.map fun v : ℕ => (v : Fin k))

def ClosedTile.CheckedWith (p : ClosedTile) (extra : Multiset ℕ) (w pad : ℕ) (S : Finset ℕ) (o : ℕ → ℕ) : Prop :=
  let k := p.cells+pad+1
  let G := window k S o p.cells
  let C := Table.cycles G (p.vertices k)
  (∀ i j, G.Adj i j → (C.filter fun c => decide (s(i,j) ∈ c.edges)).length = 1) ∧
    (C.map SimpleGraph.Cycle.length : Multiset ℕ) = parts p.x p.y p.z + extra ∧
    0 < p.cells ∧ 3*p.x+4*p.y+5*p.z+extra.sum=w*p.cells

instance (p : ClosedTile) (extra : Multiset ℕ) (w pad : ℕ) (S : Finset ℕ) (o : ℕ → ℕ) :
    Decidable (p.CheckedWith extra w pad S o) := by unfold ClosedTile.CheckedWith; infer_instance

abbrev ClosedTile.Checked (p : ClosedTile) := p.CheckedWith 0

theorem ClosedTile.packWith {p : ClosedTile} {extra : Multiset ℕ} {w pad : ℕ} (hs : Short n S)
    (bound : ∀ d ∈ S, o d+d ≤ pad+1) (room : p.cells+pad+1 ≤ n)
    (h : p.CheckedWith extra w pad S o) : Pack n S o p.cells (parts p.x p.y p.z + extra) := by
  intro a _
  apply place hs o room (fun d hd => by have := bound d hd; omega)
  exact Table.realizes _ (p.vertices _) _ h.1 h.2.1

def ClosedTile.Usable (p : ClosedTile) (P : ℕ → ℕ → ℕ → Prop) (x y z : ℕ) : Prop :=
  p.x ≤ x ∧ p.y ≤ y ∧ p.z ≤ z ∧ P (x-p.x) (y-p.y) (z-p.z)

instance (p : ClosedTile) (P : ℕ → ℕ → ℕ → Prop) [∀ a b c, Decidable (P a b c)] (x y z : ℕ) :
    Decidable (p.Usable P x y z) := by unfold ClosedTile.Usable; infer_instance

theorem pack_available (hs : Short n S) {w pad : ℕ} (positive : 0 < w)
    (B : List ClosedTile) (P : ℕ → ℕ → ℕ → Prop)
    (tables : ∀ p ∈ B, p.Checked w pad S o) (available : ∀ p ∈ B, Pack n S o p.cells (parts p.x p.y p.z))
    (peel : ∀ x y z, P x y z → 0<x+y+z → (3*x+4*y+5*z)%w=0 →
      ∃ p ∈ B, p.Usable P x y z)
    (t x y z : ℕ) (total : 3*x+4*y+5*z=w*t) (ok : P x y z) :
    Pack n S o t (parts x y z) := by
  induction t using Nat.strong_induction_on generalizing x y z with
  | h t ih =>
    by_cases zero : x+y+z=0
    · obtain ⟨rfl,rfl,rfl⟩ : x=0 ∧ y=0 ∧ z=0 := by omega
      have ht : t=0 := by simpa [Nat.ne_of_gt positive] using total.symm
      subst t
      simpa [parts,rep] using (pack_zero (o := o) hs)
    obtain ⟨p,hp,hx,hy,hz,hP⟩ := peel x y z ok (by omega) (by simp [total])
    have check := tables p hp
    have eq : 3*p.x+4*p.y+5*p.z = w*p.cells := by simpa using check.2.2.2
    have lower : p.cells ≤ t := by
      by_contra! lt
      have := Nat.mul_lt_mul_of_pos_left lt positive
      omega
    apply pack_step (i := p.x) (j := p.y) (k := p.z) (b := p.cells) hs (available p hp) lower hx hy hz
    apply ih _ (by have hc : 0 < p.cells := check.2.2.1; omega) _ _ _ _ hP
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_sub,Nat.mul_sub]
    omega

theorem pack_tiles (hs : Short n S) {w pad : ℕ} (positive : 0 < w)
    (B : List ClosedTile) (P : ℕ → ℕ → ℕ → Prop)
    (bound : ∀ d ∈ S, o d+d ≤ pad+1)
    (tables : ∀ p ∈ B, p.Checked w pad S o) (room : ∀ p ∈ B, p.cells+pad+1 ≤ n)
    (peel : ∀ x y z, P x y z → 0<x+y+z → (3*x+4*y+5*z)%w=0 →
      ∃ p ∈ B, p.Usable P x y z)
    (t x y z : ℕ) (total : 3*x+4*y+5*z=w*t) (ok : P x y z) :
    Pack n S o t (parts x y z) := by
  apply pack_available hs positive B P tables _ peel t x y z total ok
  intro p hp
  simpa using ClosedTile.packWith hs bound (room p hp) (tables p hp)

end TwoHams.JGraph
end

/- JGraph5 -/
section
open SimpleGraph

namespace TwoHams.JGraph.Width5

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
abbrev S : Finset ℕ := {1,2,3,4,6}
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def o : ℕ → ℕ
  | 1 => 2
  | 2 => 2
  | 3 => 3
  | _ => 0

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def tiles : List ClosedTile := [
  ⟨1,0,0,1,
    [[0,6,3,2,4]]⟩,
  ⟨3,1,3,0,
    [[0,6,2,4], [1,7,4,5], [2,8,5,3], [3,4,6]]⟩,
  ⟨3,2,1,1,
    [[0,6,4], [1,7,4,3,5], [3,2,6], [2,8,5,4]]⟩,
  ⟨4,0,5,0,
    [[0,6,2,4], [1,7,4,5], [2,8,5,3], [3,7,5,6], [3,9,6,4]]⟩,
  ⟨4,4,2,0,
    [[0,6,2,4], [1,7,5], [2,8,5,3], [4,3,7], [3,9,6], [4,6,5]]⟩,
  ⟨5,3,4,0,
    [[0,6,2,4], [1,7,3,5], [2,8,4,3], [3,9,6], [4,6,5], [4,10,7], [5,7,6,8]]⟩,
  ⟨5,5,0,2,
    [[0,6,7,3,4], [2,8,6,9,3], [2,6,4], [5,4,8], [1,7,5], [3,5,6], [4,10,7]]⟩,
  ⟨5,7,1,0,
    [[0,6,4], [3,9,6,5], [4,10,7], [1,7,5], [3,7,6], [2,4,3], [5,4,8], [2,8,6]]⟩,
  ⟨6,2,6,0,
    [[0,6,2,4], [1,7,3,5], [2,8,4,3], [3,9,6], [4,10,7,6], [5,6,8], [4,5,9,7], [5,11,8,7]]⟩,
  ⟨6,6,3,0,
    [[0,6,2,4], [1,7,3,5], [2,8,4,3], [3,9,6], [4,6,5], [4,10,7], [5,9,7], [5,11,8], [6,8,7]]⟩,
  ⟨6,10,0,0,
    [[0,6,4], [1,7,5], [2,8,4], [3,2,6], [3,9,7], [3,5,4], [4,10,7], [5,11,8], [6,5,9], [6,8,7]]⟩,
  ⟨7,5,5,0,
    [[0,6,2,4], [1,7,3,5], [2,8,4,3], [3,9,6], [4,6,5], [5,9,7], [5,11,8], [6,12,9,8], [7,6,10], [4,10,8,7]]⟩,
  ⟨7,9,2,0,
    [[0,6,2,4], [1,7,5], [2,8,4,3], [3,7,6], [4,6,5], [5,11,8], [3,9,5], [6,12,9], [6,10,8], [4,10,7], [7,9,8]]⟩,
  ⟨8,12,1,0,
    [[0,6,7,4], [2,8,4], [3,2,6], [3,9,7], [3,5,4], [4,10,6], [5,6,8], [5,11,9], [1,7,5], [6,12,9], [7,13,10], [8,7,11], [8,10,9]]⟩]

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
abbrev Good (x y z : ℕ) : Prop :=
  (x ≠ 2 ∨ y ≠ 1 ∨ z ≠ 0) ∧ (x % 10 ≠ 5 ∨ y ≠ 0 ∨ 2 ≤ z)

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked : ∀ p ∈ tiles, p.Checked 5 5 S o := by decide +kernel

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem peel (x y z : ℕ) (ok : Good x y z) (pos : 0 < x+y+z)
    (eq : (3*x+4*y+5*z)%5=0) : ∃ p ∈ tiles, p.Usable Good x y z := by
  by_cases large : 13 ≤ x
  · refine ⟨tiles[10],by decide,?_⟩
    change 10 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ Good (x-10) (y-0) (z-0)
    unfold Good at *
    omega
  by_cases large : 7 ≤ y
  · refine ⟨tiles[3],by decide,?_⟩
    change 0 ≤ x ∧ 5 ≤ y ∧ 0 ≤ z ∧ Good (x-0) (y-5) (z-0)
    unfold Good at *
    omega
  by_cases large : 3 ≤ z
  · refine ⟨tiles[0],by decide,?_⟩
    change 0 ≤ x ∧ 0 ≤ y ∧ 1 ≤ z ∧ Good (x-0) (y-0) (z-1)
    unfold Good at *
    omega
  have finite : ∀ i : Fin 13, ∀ j : Fin 7, ∀ k : Fin 3, Good i j k →
      0 < i.val+j.val+k.val → (3*i.val+4*j.val+5*k.val)%5=0 →
      ∃ p ∈ tiles, p.Usable Good i j k := by decide +kernel
  exact finite ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩ ok pos eq

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem pack345 {n : ℕ} [NeZero n] (hn : 15 ≤ n) (t x y z : ℕ)
    (total : 3*x+4*y+5*z=5*t) (ok : (x ≠ 2 ∨ y ≠ 1 ∨ z ≠ 0) ∧ (x % 10 ≠ 5 ∨ y ≠ 0 ∨ 2 ≤ z)) : Pack n S o t (parts x y z) := by
  have hs : Short n S := by
    intro d hd
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hd
    omega
  have fits : ∀ p ∈ tiles, p.cells+5+1 ≤ 15 := by decide
  exact pack_tiles hs (by decide) tiles Good (by decide) checked
    (fun p hp => (fits p hp).trans hn) peel t x y z total ok

end TwoHams.JGraph.Width5
end

/- EvenFiveSwitch -/
section
open SimpleGraph AlspachConjecture OMA.AlspachSwitch Multiset
namespace TwoHams.FiveSwitch

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
abbrev W := Fin 10
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
abbrev headGraph := JGraph.window 10 JGraph.Width5.S JGraph.Width5.o 4
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
abbrev headEdges := headGraph.edgeFinset.val

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private def rows (z : W) : List (List W) :=
  if z=5 then [[0,2,8,5,4],[0,5,6],[1,5,7],[2,4,6],[3,4,7],[3,6,9]]
  else if z=7 then [[0,2,8,5,6],[0,4,7],[1,5,7],[2,4,6],[3,4,5],[3,6,9]]
  else [[0,2,8,5,4],[0,6,9],[1,5,7],[2,4,6],[3,4,7],[3,5,6]]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private def family (z : W) : Family W := Table.cycles (completeGraph W) (rows z)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem start : incidence (0 : W) 3 2 headEdges = 1 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem partners : ∀ z : W, z≠2 → incidence 0 3 z headEdges=1 →
    covered (family z) = headEdges.map (pairSwitch 0 3 2 z) ∧
    lengths (family z) = rep 5 3 + {5} := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem repair {n : ℕ} (f : W ↪ Fin n) (P : Family (Fin n))
    (M : Multiset (Sym2 (Fin n))) (hm : BHP.MatchingOrEmpty M)
    (full : covered P + M + headEdges.map (Sym2.map f) = allEdges (Fin n)) :
    ∃ Q : Family (Fin n), covered Q + M = allEdges (Fin n) ∧
      lengths Q = (rep 5 3 + {5}) + lengths P := by
  classical
  obtain ⟨z,ne,inc,R,N,matching,_,len,cover⟩ := BHP.embedded_mixed_switch f 0 3 2
    (by decide) headEdges start 0 (by simp [incidence]) (by simp) P M hm (by simpa using full)
  obtain ⟨cert,size⟩ := partners z ne inc
  let g : completeGraph W →g completeGraph (Fin n) := ⟨f,fun h => f.injective.ne h⟩
  let lift := BHP.liftCycle g f.injective
  have transport (C : Family W) : covered (C.map lift) = (covered C).map (Sym2.map f) := by
    induction C using Multiset.induction_on with
    | empty => rfl
    | cons c C ih =>
      rw [map_cons,show covered (lift c ::ₘ _) = ((lift c).edges : Multiset _) + covered (C.map lift) from cons_bind ..,
        show covered (c ::ₘ C) = (c.edges : Multiset _) + covered C from cons_bind .., Multiset.map_add,ih]
      congr 1
      exact congrArg (fun L : List (Sym2 (Fin n)) => (L : Multiset (Sym2 (Fin n)))) (c.walk.edges_map g)
  let F := (family z).map lift
  have done : covered (F+R) + N = allEdges (Fin n) := by
    rw [show covered (F+R)=covered F+covered R from add_bind .., add_assoc,add_comm (covered F)]
    simpa [F,transport,cert] using cover
  obtain ⟨Q,hQ,lQ⟩ := BHP.restore_matching _ M N (F+R) matching done
  refine ⟨Q,hQ,?_⟩
  change lengths Q = lengths (F+R) at lQ
  change lengths R = lengths P at len
  rw [lQ, lengths, Multiset.map_add]
  exact congrArg₂ (·+·) ((BHP.lengths_lift g f.injective _).trans size) len

end TwoHams.FiveSwitch
end

/- Packing -/
section
namespace BHP
open SimpleGraph AlspachConjecture
variable {V : Type*} {G H : SimpleGraph V}

theorem transfer_family (C : Multiset (Cycle G))
    (hs : ∀ c ∈ C, ∀ e ∈ c.edges, e ∈ H.edgeSet) :
    ∃ D : Multiset (Cycle H), lengths D = lengths C ∧ ∀ e, coverage D e = coverage C e := by
  classical
  let pull (c : {c // c ∈ C}) : Cycle H :=
    ⟨c.val.base, c.val.walk.transfer H (hs _ c.property), c.val.isCycle.transfer _⟩
  have he (c : {c // c ∈ C}) : (pull c).edges = c.val.edges := Walk.edges_transfer ..
  have hl (c : {c // c ∈ C}) : (pull c).length = c.val.length := Walk.length_transfer ..
  refine ⟨C.attach.map pull, ?_, ?_⟩
  · unfold lengths
    rw [Multiset.map_map]
    exact (Multiset.map_congr rfl fun c _ => hl c).trans (C.attach_map_val' _)
  · intro e
    unfold coverage
    rw [Multiset.filter_map, Multiset.card_map]
    conv_rhs => rw [← C.attach_map_val, Multiset.filter_map, Multiset.card_map]
    exact congrArg Multiset.card (Multiset.filter_congr (fun c _ => by simp [he]))

theorem edge_of_positive_coverage {C : Multiset (Cycle G)} {e : Sym2 V} (hc : 0 < coverage C e) :
    e ∈ G.edgeSet := by
  classical
  obtain ⟨c,hc⟩ := Multiset.card_pos_iff_exists_mem.mp hc
  exact c.walk.edges_subset_edgeSet (Multiset.mem_filter.mp hc).2

open Classical in
theorem realize_packing [Fintype V] [dv : DecidableEq V] [DecidableRel H.Adj]
    (C : Multiset (Cycle G)) (hc : ∀ e, coverage C e = if e ∈ H.edgeSet then 1 else 0) :
    ∃ D : Multiset (Cycle H), IsCycleDecomposition H D ∧ lengths D = lengths C := by
  classical
  have hdec : dv = (fun x y => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  subst dv
  have hs (c) (hm : c ∈ C) (e) (he : e ∈ c.edges) : e ∈ H.edgeSet := by
    by_contra hn
    have hx : 0 < coverage C e := Multiset.card_pos_iff_exists_mem.mpr
      ⟨c,Multiset.mem_filter.mpr ⟨hm,he⟩⟩
    simp [hc,hn] at hx
  obtain ⟨D,hl,hd⟩ := transfer_family C hs
  refine ⟨D,(decomposition_iff_coverage _).mpr (fun e he => ?_),hl⟩
  rw [hd,hc,if_pos (mem_edgeFinset.mp he)]

end BHP
end

/- MatchingEdgeModel -/
section
namespace BHP
open Multiset SimpleGraph AlspachConjecture OMA.AlspachSwitch

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
theorem perfect_matching_edges (I : (completeGraph V).Subgraph) (hI : I.IsPerfectMatching) :
    MatchingOrEmpty I.spanningCoe.edgeFinset.val := by
  classical
  let m (x : V) := (Subgraph.isPerfectMatching_iff.mp hI x).choose
  have adj (x) : I.Adj x (m x) := (Subgraph.isPerfectMatching_iff.mp hI x).choose_spec.1
  have inv (x) : m (m x) = x := hI.1.eq_of_adj_left (adj _) (adj x).symm
  refine Or.inr ⟨m,inv,fun x => (I.adj_sub (adj x)).symm,?_⟩
  intro a b
  by_cases h : m a = b
  · rw [if_pos h]
    exact nodup_iff_count_eq_one.mp I.spanningCoe.edgeFinset.nodup _
      (mem_edgeFinset.mpr (h ▸ adj a))
  · rw [if_neg h,count_eq_zero]
    intro he
    exact h (hI.1.eq_of_adj_left (adj a) (mem_edgeFinset.mp he))

omit [Fintype V] in
theorem count_covered_eq_coverage (C : Family V) (e : Sym2 V) :
    (covered C).count e = coverage C e := by
  classical
  induction C using Multiset.induction_on with
  | empty => simp [covered,coverage]
  | cons c C ih =>
    rw [show covered (c ::ₘ C) = (c.edges : Multiset _) + covered C from cons_bind ..,
      count_add, ih,coverage_cons]
    by_cases h : e ∈ c.edges
    · rw [if_pos h, nodup_iff_count_eq_one.mp (show (c.edges : Multiset (Sym2 V)).Nodup from c.isCycle.isTrail.edges_nodup) _ h]
    · rw [if_neg h, count_eq_zero_of_notMem h]

open Classical in
theorem realizes_off_matching (I : (completeGraph V).Subgraph) (P : Family V)
    (full : covered P + I.spanningCoe.edgeFinset.val = allEdges V) :
    ∃ D : Multiset (SimpleGraph.Cycle (completeGraph V \ I.spanningCoe)),
      IsCycleDecomposition _ D ∧ lengths D = lengths P := by
  classical
  apply realize_packing P
  intro e
  have h := congrArg (count e) full
  rw [count_add,count_covered_eq_coverage] at h
  induction e using Sym2.ind with
  | h a b =>
    rw [full_count] at h
    by_cases hi : I.Adj a b
    · have one := nodup_iff_count_eq_one.mp I.spanningCoe.edgeFinset.nodup _
        (mem_edgeFinset.mpr hi : s(a,b) ∈ I.spanningCoe.edgeFinset)
      change coverage P s(a,b) = if a ≠ b ∧ ¬ I.Adj a b then 1 else 0
      rw [if_neg (fun hh => hh.2 hi)]
      rw [one,if_neg (I.adj_sub hi)] at h
      omega
    · have zero := count_eq_zero_of_notMem (show s(a,b) ∉ I.spanningCoe.edgeFinset.val from
        fun hm => hi (mem_edgeFinset.mp hm))
      change coverage P s(a,b) = if a ≠ b ∧ ¬ I.Adj a b then 1 else 0
      rw [zero,add_zero] at h
      by_cases eq : a = b <;> simpa [eq,hi] using h

open Classical in
theorem matching_complement_edges (I : (completeGraph V).Subgraph) :
    (completeGraph V \ I.spanningCoe).edgeFinset.val + I.spanningCoe.edgeFinset.val = allEdges V := by
  classical
  have cnt (s : Finset (Sym2 V)) (e : Sym2 V) : s.val.count e = if e ∈ s then 1 else 0 := by
    by_cases h : e ∈ s
    · exact (nodup_iff_count_eq_one.mp s.nodup _ h).trans (if_pos h).symm
    · rw [if_neg h,count_eq_zero]; exact h
  apply Multiset.ext.mpr
  intro e
  induction e using Sym2.ind with
  | h a b =>
    rw [count_add,full_count]
    simp only [cnt,mem_edgeFinset,mem_edgeSet]
    change (if a ≠ b ∧ ¬ I.Adj a b then 1 else 0) + (if I.Adj a b then 1 else 0) =
      if a = b then 0 else 1
    have ne : I.Adj a b → a ≠ b := fun h => I.adj_sub h
    split_ifs <;> grind

open Classical in
theorem packing_from_decomposition {G : SimpleGraph V} [DecidableRel G.Adj]
    (M : Multiset (Sym2 V)) (model : G.edgeFinset.val + M = allEdges V)
    {D : Multiset (SimpleGraph.Cycle G)} (hd : IsCycleDecomposition G D) :
    ∃ P : Family V, lengths P = lengths D ∧ covered P + M = allEdges V := by
  classical
  obtain ⟨P,lp,cov⟩ := transfer_family (H := completeGraph V) D (fun c _ e he =>
    (SimpleGraph.edgeSet_mono (show G ≤ completeGraph V from le_top)) (c.walk.edges_subset_edgeSet he))
  refine ⟨P,lp,?_⟩
  suffices eq : covered P = G.edgeFinset.val by rw [eq,model]
  apply Multiset.ext.mpr
  intro e
  rw [count_covered_eq_coverage,cov]
  by_cases h : e ∈ G.edgeFinset
  · exact ((decomposition_iff_coverage _).mp hd e h).trans
      (nodup_iff_count_eq_one.mp G.edgeFinset.nodup _ h).symm
  · rw [count_eq_zero_of_notMem h]
    by_contra! pos
    exact h (mem_edgeFinset.mpr (edge_of_positive_coverage (by omega : 0 < coverage D e)))

end BHP
end

/- EvenFive -/
section
open SimpleGraph AlspachConjecture OMA.AlspachSwitch
namespace TwoHams
open JGraph

theorem specialcase1_even {n x : ℕ} [NeZero n] (hn : 16 ≤ n) (mod : n%6=4)
    (wt : 3*x+5=5*n) {b : Multiset ℕ} (bulkPart : ExtendsCirculant n 5 b) :
    MatchedRealizes n ((rep x 3 + {5}) + b) := by
  classical
  obtain ⟨J,hJ,sub,bulkCycles⟩ := bulkPart
  let K := completeGraph (Fin n) \ J.spanningCoe
  let S := Width5.S
  let o := Width5.o
  let H := block n S o 0 4
  let T := block n S o 4 (n-4)
  let f := windowEmbedding (n:=n) 0 (by omega : 10 ≤ n)
  have short : Short n S := by
    intro j hj
    simp only [S,Width5.S,Finset.mem_insert,Finset.mem_singleton] at hj
    omega
  have split : Circulant n (jumps 5) = H ⊔ T ∧ Disjoint H.edgeSet T.edgeSet := by
    have split := split_block short o (a:=0) (t:=4) (u:=n-4) (by omega)
    simpa only [Nat.zero_add,show 4+(n-4)=n by omega,full short o,show jumps 5=S by decide] using split
  have head : FiveSwitch.headGraph.map f = H :=
    map_window short o (by omega) (by decide) 0
  have cycles : Realizes T (rep (10*(n/6)) 3) := by
    have t := Width5.pack345 (n:=n) (by omega) (n-4) (10*(n/6)) 0 0 (by omega)
      (by constructor <;> omega)
    simpa [T,parts,rep] using t 4 (by omega)
  have hH : H ≤ K := le_sup_left.trans (split.1 ▸ sub)
  have hT : T ≤ K := le_sup_right.trans (split.1 ▸ sub)
  have off : Realizes (K \ H) (rep (10*(n/6)) 3 + b) := by
    rw [split.1] at bulkCycles
    apply join (G:=T) (H:=K \ (H ⊔ T)) _ _ _ cycles bulkCycles
    · intro u v ht
      exact ⟨hT ht,fun hh => (Set.disjoint_left.mp split.2 : ∀ ⦃e⦄, e∈H.edgeSet → e∈T.edgeSet → False) (show s(u,v)∈H.edgeSet from hh) ht⟩
    · intro u v ht
      exact ⟨ht.1,fun hh => ht.2 (Or.inl hh)⟩
    · intro e he
      induction e using Sym2.ind with
      | h u v =>
        change K.Adj u v ∧ ¬H.Adj u v at he
        change (K.Adj u v ∧ ¬(H.Adj u v ∨ T.Adj u v)) ↔ ¬T.Adj u v
        tauto
  obtain ⟨C,cov,sizes⟩ := off
  let M := J.spanningCoe.edgeFinset.val
  have headEdges : H.edgeFinset.val = FiveSwitch.headEdges.map (Sym2.map f) := by
    apply (Multiset.Nodup.ext H.edgeFinset.nodup (Multiset.Nodup.map (Sym2.map.injective f.injective)
      (show FiveSwitch.headEdges.Nodup from Finset.nodup _))).mpr
    intro e
    simp only [Multiset.mem_map,Finset.mem_val,mem_edgeFinset,←head,edgeSet_map,Set.mem_image]
    rfl
  have model : (K \ H).edgeFinset.val + (M + FiveSwitch.headEdges.map (Sym2.map f)) = allEdges (Fin n) := by
    rw [←headEdges,add_comm M H.edgeFinset.val,←add_assoc]
    have subE : H.edgeFinset ⊆ K.edgeFinset := fun _ h => mem_edgeFinset.mpr
      (edgeSet_mono hH (mem_edgeFinset.mp h))
    rw [edgeFinset_sdiff]
    change (K.edgeFinset.val-H.edgeFinset.val+H.edgeFinset.val)+M = _
    rw [tsub_add_cancel_of_le (Finset.val_le_iff.mpr subE)]
    exact BHP.matching_complement_edges J
  obtain ⟨P,len,cover⟩ := BHP.packing_from_decomposition (G:=K \ H) (M + FiveSwitch.headEdges.map (Sym2.map f))
    (by convert model using 2; congr!) (BHP.change_decomposition_instances cov)
  obtain ⟨Q,done,lQ⟩ := FiveSwitch.repair f P M (BHP.perfect_matching_edges J hJ) (by
    simpa only [add_assoc] using cover)
  obtain ⟨F,hF,fSize⟩ := BHP.realizes_off_matching J Q done
  refine ⟨J,hJ,F,BHP.change_decomposition_instances hF,?_⟩
  rw [fSize,lQ,len,sizes,show x=5+10*(n/6) by omega]
  simp only [rep,Multiset.replicate_add]
  abel

end TwoHams
end

open SimpleGraph AlspachConjecture TwoHams
open scoped Classical

theorem stepH3 : OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3]
  intro n ev hn inst x b mod wt bulk
  exact specialcase1_even hn mod wt bulk

end Isol3

namespace Isol4



/-! Even-order cycle decompositions. -/

/- Circulant -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

def Circulant (n : ℕ) [NeZero n] (S : Finset ℕ) : SimpleGraph (Fin n) :=
  circulantGraph {d | d.val ∈ S}

open Classical in
def Realizes {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (m : Multiset ℕ) : Prop :=
  ∃ C : Multiset (Cycle G), IsCycleDecomposition G C ∧ lengths C = m

variable {V : Type*} {G H K : SimpleGraph V}

def liftCycle (h : G ≤ K) (c : Cycle G) : Cycle K :=
  ⟨c.base, c.walk.mapLe h, c.isCycle.map (by exact Function.injective_id)⟩

@[simp] theorem lift_edges (h : G ≤ K) (c : Cycle G) :
    (liftCycle h c).edges = c.edges := c.walk.edges_mapLe_eq_edges h

@[simp] theorem lift_length (h : G ≤ K) (c : Cycle G) :
    (liftCycle h c).length = c.length := c.walk.length_mapLe h

open Classical in
private theorem count_lift [DecidableEq V] (h : G ≤ K) (C : Multiset (Cycle G)) (e : Sym2 V) :
    ((C.map (liftCycle h)).filter fun c => e ∈ c.edges).card =
      (C.filter fun c => e ∈ c.edges).card := by
  induction C using Multiset.induction_on with
  | empty => simp
  | cons a s ih => by_cases he : e ∈ a.edges <;> simp [he, ih]

open Classical in
private theorem count_edges [Fintype V] [DecidableEq V] (C : Multiset (Cycle G)) (hc : IsCycleDecomposition G C)
    (e : Sym2 V) : (C.filter fun c => e ∈ c.edges).card = if e ∈ G.edgeSet then 1 else 0 := by
  split_ifs with he
  · exact hc e (mem_edgeFinset.mpr he)
  · suffices C.filter (fun c => e ∈ c.edges) = 0 by simp [this]
    apply Multiset.eq_zero_iff_forall_notMem.mpr
    intro c hc'
    exact he (c.walk.edges_subset_edgeSet (Multiset.mem_filter.mp hc').2)

theorem join [Fintype V] [DecidableEq V] {m r : Multiset ℕ} (hg : G ≤ K) (hh : H ≤ K)
    (partition : ∀ e ∈ K.edgeSet, e ∈ H.edgeSet ↔ e ∉ G.edgeSet)
    (a : Realizes G m) (b : Realizes H r) : Realizes K (m + r) := by
  classical
  obtain ⟨A, hA, rfl⟩ := a
  obtain ⟨B, hB, rfl⟩ := b
  refine ⟨A.map (liftCycle hg) + B.map (liftCycle hh), ?_, ?_⟩
  · intro e he
    rw [Multiset.filter_add, Multiset.card_add, count_lift, count_lift,
      count_edges A hA, count_edges B hB]
    have := partition e (mem_edgeFinset.mp he)
    split_ifs <;> tauto
  · simp [lengths, Multiset.map_map]

end TwoHams
end

/- Ancestor -/
section
namespace TwoHams

abbrev rep (k d : ℕ) := Multiset.replicate k d

def parts (x y z : ℕ) := rep x 3 + rep y 4 + rep z 5

def middle (n : ℕ) (a : Multiset ℕ) := a.filter fun x => 6 ≤ x ∧ x < n

def Ancestor (n : ℕ) (a : Multiset ℕ) : Prop :=
  (middle n a).card ≤ 1 ∧
  (3 ≤ a.count 5 → 2 * a.count 4 + 6 ≤ n) ∧
  (2 ≤ a.count 5 → 3 * a.count 3 + 10 ≤ n) ∧
  (1 ≤ a.count 4 → 1 ≤ a.count 5 → 3 * a.count 3 + 9 ≤ n) ∧
  (1 ≤ a.count 4 → ∀ x : ℕ, n ≤ x + 2 → x < n → a.count x = 0) ∧
  (1 ≤ a.count 5 → ∀ x : ℕ, n ≤ x + 4 → x < n → a.count x = 0)

@[simp] theorem sum_parts (x y z : ℕ) : (parts x y z).sum = 3*x + 4*y + 5*z := by
  simp [parts, rep, Nat.mul_comm]

end TwoHams
end

/- Selection -/
section
namespace TwoHams

structure Selection (w p q r d : ℕ) (few other : Prop) where
  i : ℕ
  j : ℕ
  k : ℕ
  l : ℕ
  t : ℕ
  u : ℕ
  v : ℕ
  h : ℕ
  p_eq : p = i+t
  q_eq : q = j+u
  r_eq : r = k+v
  d_eq : d = l+h
  size : ℕ
  width : size = w + 3*i + 4*j + 5*k + l
  range : 2 ≤ size ∧ size ≤ 8
  low : few → size ≤ 7
  tiny : size ≤ 3 → t = 0 ∧ u = 0 ∧ v = 0 ∧ 1 ≤ h ∧ l ≤ 1
  two : size = 2 → l = 1
  large : 4 ≤ size → 2 ≤ h ∧ l = 0
  types : (few → v = 0) ∧ (¬ few → t = 0 ∧ u = 0)
  exception : size = 5 → 0 < j ∨ 0 < k ∨ other

end TwoHams
end

/- MsLemma -/
section
namespace TwoHams

def smallList (n x y z l : ℕ) (E : Multiset ℕ) := parts x y z + E + rep l n

def bulk (n t q r h : ℕ) := parts (t*n) (q*n) (r*n) + rep h n

structure Partition (n : ℕ) (a : Multiset ℕ) where
  x : ℕ
  y : ℕ
  z : ℕ
  l : ℕ
  t : ℕ
  q : ℕ
  r : ℕ
  h : ℕ
  w : ℕ
  split : a = smallList n x y z l (middle n a) + bulk n t q r h
  sum_small : (smallList n x y z l (middle n a)).sum = w*n
  widths : 2 ≤ w ∧ w ≤ 8
  few_width : a.count 5 ≤ 2 → w ≤ 7
  tiny : w ≤ 3 → t = 0 ∧ q = 0 ∧ r = 0 ∧ 1 ≤ h ∧ l ≤ 1
  two : w = 2 → l = 1
  large : 4 ≤ w → 2 ≤ h ∧ l = 0
  types : (a.count 5 ≤ 2 → r = 0) ∧ (¬ a.count 5 ≤ 2 → t = 0 ∧ q = 0)
  exception : w = 5 → 0 < y + z + (middle n a).sum

end TwoHams
end

/- SmallSpec -/
section
namespace TwoHams

def jumps (w : ℕ) : Finset ℕ :=
  if w = 5 ∨ w = 6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w

end TwoHams
end

/- Difference -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams

variable {n : ℕ} [NeZero n] {S : Finset ℕ}

def Short (n : ℕ) (S : Finset ℕ) : Prop := ∀ d ∈ S, 0 < d ∧ 2*d < n

def stepEdge (p : Fin n) (d : ℕ) : Sym2 (Fin n) := s(p, p + (d : Fin n))

theorem step_unique {p q : Fin n} {d f : ℕ} (hd : 0 < d ∧ 2*d < n)
    (hf : 0 < f ∧ 2*f < n) (he : stepEdge p d = stepEdge q f) : p = q ∧ d = f := by
  rcases Sym2.eq_iff.mp he with ⟨rfl,h⟩ | ⟨h,h'⟩
  · have hc := congrArg Fin.val (add_left_cancel h)
    simp only [Fin.val_natCast, Nat.mod_eq_of_lt (show d < n by omega),
      Nat.mod_eq_of_lt (show f < n by omega)] at hc
    exact ⟨rfl,hc⟩
  · have hz : ((f+d : ℕ) : Fin n) = 0 := by
      push_cast
      rw [h, add_assoc] at h'
      exact add_left_cancel (h'.trans (add_zero q).symm)
    have hz' := congrArg Fin.val hz
    simp only [Fin.val_natCast, Nat.mod_eq_of_lt (show f+d < n by omega), Fin.val_zero] at hz'
    omega

theorem circulant_edge_iff (short : Short n S) (e : Sym2 (Fin n)) :
    e ∈ (Circulant n S).edgeSet ↔ ∃ d ∈ S, ∃ p : Fin n, e = stepEdge p d := by
  induction e using Sym2.ind with
  | h a b =>
    change (a ≠ b ∧ ((a-b).val ∈ S ∨ (b-a).val ∈ S)) ↔ _
    constructor
    · rintro ⟨_,hab|hba⟩
      · exact ⟨_,hab,b,by simp [stepEdge]⟩
      · exact ⟨_,hba,a,by simp [stepEdge]⟩
    · rintro ⟨d,hd,p,he⟩
      obtain ⟨dp,db⟩ := short d hd
      have val : ((d : Fin n)).val = d := Nat.mod_eq_of_lt (by omega)
      have nz : (d : Fin n) ≠ 0 := by intro hz; rw [hz] at val; simp at val; omega
      rcases Sym2.eq_iff.mp he with ⟨ha,hb⟩|⟨ha,hb⟩ <;> subst a <;> subst b <;> simp_all

def shift (t : Fin n) : Circulant n S →g Circulant n S where
  toFun x := x+t
  map_rel' := (circulantGraph_adj_translate).mpr

def shiftCycle (t : Fin n) (c : Cycle (Circulant n S)) : Cycle (Circulant n S) :=
  ⟨c.base+t, c.walk.map (shift t), c.isCycle.map (add_left_injective t)⟩

@[simp] theorem shift_length (t : Fin n) (c : Cycle (Circulant n S)) :
    (shiftCycle t c).length = c.length := c.walk.length_map _

private theorem step_shift (p t : Fin n) (d : ℕ) :
    Sym2.map (fun x => x+t) (stepEdge p d) = stepEdge (p+t) d := by
  simp [stepEdge, add_right_comm]

theorem develop (short : Short n S) (c : Cycle (Circulant n S)) (origin : ℕ → Fin n)
    (starter : ∀ e, e ∈ c.edges ↔ ∃ d ∈ S, e = stepEdge (origin d) d) :
    Realizes (Circulant n S) (Multiset.replicate n c.length) := by
  classical
  have shifted (t : Fin n) (e : Sym2 (Fin n)) :
      e ∈ (shiftCycle t c).edges ↔ ∃ d ∈ S, e = stepEdge (origin d+t) d := by
    change e ∈ (c.walk.map (shift t)).edges ↔ _
    rw [Walk.edges_map, List.mem_map]
    constructor
    · rintro ⟨f,hf,rfl⟩
      obtain ⟨d,hd,rfl⟩ := (starter f).mp hf
      exact ⟨d,hd,step_shift ..⟩
    · rintro ⟨d,hd,rfl⟩
      exact ⟨_,(starter _).mpr ⟨d,hd,rfl⟩,step_shift ..⟩
  refine ⟨Finset.univ.val.map (fun t => shiftCycle t c), ?_, ?_⟩
  · intro e he
    obtain ⟨d,hd,p,rfl⟩ := (circulant_edge_iff short e).mp (mem_edgeFinset.mp he)
    rw [Multiset.filter_map, Multiset.card_map]
    change (Finset.univ.filter _).card = 1
    apply Finset.card_eq_one_iff_existsUnique.mpr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, shifted]
    refine ⟨p-origin d, ⟨d, hd, by simp⟩, ?_⟩
    rintro t ⟨f,hf,ht⟩
    obtain ⟨hpos,rfl⟩ := step_unique (short d hd) (short f hf) ht
    rw [hpos]
    abel
  · simp [lengths, Function.comp_def]; rfl

end TwoHams
end

/- Relabel -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

def relabelCycle (f : G ≃g H) (c : Cycle G) : Cycle H :=
  ⟨f c.base, c.walk.map f.toHom, c.isCycle.map f.injective⟩

@[simp] theorem relabel_length (f : G ≃g H) (c : Cycle G) :
    (relabelCycle f c).length = c.length := c.walk.length_map _

theorem relabel_edges (f : G ≃g H) (c : Cycle G) (e : Sym2 V) :
    Sym2.map f e ∈ (relabelCycle f c).edges ↔ e ∈ c.edges := by
  change _ ∈ (c.walk.map f.toHom).edges ↔ _
  rw [Walk.edges_map, List.mem_map]
  exact ⟨fun ⟨d,hd,he⟩ => (Sym2.map.injective f.injective he) ▸ hd,
    fun h => ⟨e,h,rfl⟩⟩

theorem relabel [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (f : G ≃g H) {m : Multiset ℕ} (hm : Realizes G m) : Realizes H m := by
  classical
  obtain ⟨C,hC,rfl⟩ := hm
  refine ⟨C.map (relabelCycle f), ?_, ?_⟩
  · intro e he
    induction e using Sym2.ind with
    | h x y =>
      obtain ⟨u,rfl⟩ := f.surjective x
      obtain ⟨v,rfl⟩ := f.surjective y
      have hg : s(u,v) ∈ G.edgeFinset :=
        mem_edgeFinset.mpr (f.map_rel_iff.mp (mem_edgeFinset.mp he))
      change (Multiset.filter (fun c : Cycle H => Sym2.map f s(u,v) ∈ c.edges) _).card = 1
      rw [Multiset.filter_map, Multiset.card_map]
      simpa only [Function.comp_def, relabel_edges] using hC s(u,v) hg
  · simp [lengths, Multiset.map_map]

end TwoHams
end

/- HamiltonSteps -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams

private theorem cycle_graph_ham {n : ℕ} (hn : 3 ≤ n) : Realizes (cycleGraph n) {n} := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3,by omega⟩
  classical
  let c : Cycle (cycleGraph (k+3)) := ⟨_,cycleGraph.cycle k,cycleGraph.isCycle_cycle⟩
  have hc : c.edges.toFinset = (cycleGraph (k+3)).edgeFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      exact mem_edgeFinset.mpr (c.walk.edges_subset_edgeSet (List.mem_toFinset.mp he))
    · have h := (cycleGraph (k+3)).sum_degrees_eq_twice_card_edges
      simp only [cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at h
      change (k+3)*2 = 2*(cycleGraph (k+3)).edgeFinset.card at h
      rw [List.card_toFinset, List.dedup_eq_self.mpr (show c.edges.Nodup from c.isCycle.edges_nodup)]
      change _ ≤ (cycleGraph.cycle k).edges.length
      rw [Walk.length_edges, cycleGraph.length_cycle]
      omega
  refine ⟨{c}, ?_, ?_⟩
  · intro e he
    have he' : e ∈ (cycleGraph (k+3)).edgeFinset := by
      convert he using 0
      congr!
    have hem : e ∈ c.edges := List.mem_toFinset.mp (hc ▸ he')
    rw [Multiset.filter_singleton, if_pos hem, Multiset.card_singleton]
  · simp [lengths,c, SimpleGraph.Cycle.length]

variable {n : ℕ} [NeZero n]

private theorem coprime_injective {d : ℕ} (hn : d.Coprime n) :
    Function.Injective (fun x : Fin n => (d : Fin n)*x) := by
  intro x y h
  have hmod : d*x.val ≡ d*y.val [MOD n] := by
    have h' := congrArg Fin.val h
    simpa [Nat.ModEq, Fin.val_mul] using h'
  exact Fin.ext ((hmod.cancel_left_of_coprime hn.symm).eq_of_lt_of_lt x.isLt y.isLt)

theorem single_ham {d : ℕ} (hs : 0 < d ∧ 2*d < n) (hd : d.Coprime n) :
    Realizes (Circulant n {d}) {n} := by
  let f := fun x : Fin n => (d : Fin n)*x
  have hi : Function.Injective f := coprime_injective hd
  have val : ((d : Fin n)).val = d := Nat.mod_eq_of_lt (by omega)
  have unitVal : (1 : Fin n).val = 1 := by
    change 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  have iffD (x : Fin n) : x.val = d ↔ x = (d : Fin n) := by rw [Fin.ext_iff, val]
  have iffOne (x : Fin n) : x.val = 1 ↔ x = 1 := by rw [Fin.ext_iff, unitVal]
  let iso : cycleGraph n ≃g Circulant n {d} := {
    toEquiv := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
    map_rel_iff' := by
      intro x y
      change (f x ≠ f y ∧ ((f x-f y).val ∈ ({d} : Finset ℕ) ∨ (f y-f x).val ∈ ({d} : Finset ℕ))) ↔ _
      rw [cycleGraph_adj']
      simp only [Finset.mem_singleton, iffD, iffOne]
      have eq1 (x y : Fin n) : f x - f y = (d : Fin n) ↔ x-y = 1 := by
        change (d : Fin n)*x - (d : Fin n)*y = _ ↔ _
        rw [← mul_sub]
        simpa [f] using (show f (x-y) = f 1 ↔ x-y = 1 from hi.eq_iff)
      rw [eq1,eq1,hi.ne_iff]
      constructor
      · exact And.right
      · intro h
        refine ⟨?_,h⟩
        rintro rfl
        have : (0 : Fin n) = 1 := by simpa using h
        have := congrArg Fin.val this
        simp_all }
  exact relabel iso (cycle_graph_ham (by omega))

theorem join_jumps {S T : Finset ℕ} (hs : Short n (S ∪ T)) (hd : Disjoint S T)
    {a b : Multiset ℕ} (ha : Realizes (Circulant n S) a) (hb : Realizes (Circulant n T) b) :
    Realizes (Circulant n (S ∪ T)) (a+b) := by
  have hS : Short n S := fun d h => hs d (Finset.mem_union_left _ h)
  have hT : Short n T := fun d h => hs d (Finset.mem_union_right _ h)
  apply join (G := Circulant n S) (H := Circulant n T) _ _ _ ha hb
  · intro x y h
    exact ⟨h.1, h.2.imp (Finset.mem_union_left _) (Finset.mem_union_left _)⟩
  · intro x y h
    exact ⟨h.1, h.2.imp (Finset.mem_union_right _) (Finset.mem_union_right _)⟩
  · intro e he
    rw [circulant_edge_iff hS, circulant_edge_iff hT]
    obtain ⟨d,hd',p,rfl⟩ := (circulant_edge_iff hs _).mp he
    constructor
    · rintro ⟨u,hu,q,hq⟩ ⟨v,hv,r,hr⟩
      have eq := (step_unique (hT u hu) (hS v hv) (hq.symm.trans hr)).2
      exact Finset.disjoint_left.mp hd hv (eq ▸ hu)
    · intro h
      refine ⟨d,?_,p,rfl⟩
      exact (Finset.mem_union.mp hd').resolve_left (fun hx => h ⟨d,hx,p,rfl⟩)

theorem coprime_hams (S : Finset ℕ) (hs : Short n S) (units : ∀ d ∈ S, d.Coprime n) :
    Realizes (Circulant n S) (Multiset.replicate S.card n) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, by simp [lengths]⟩
    intro e he
    obtain ⟨_,h,_⟩ := (circulant_edge_iff hs _).mp (mem_edgeFinset.mp he)
    simp at h
  | @insert d S h ih =>
    have sub (k) (hk : k ∈ S) : k ∈ insert d S := Finset.mem_insert_of_mem hk
    have hb := ih (fun k hk => hs k (sub k hk)) (fun k hk => units k (sub k hk))
    have ha := single_ham (hs d (Finset.mem_insert_self ..)) (units d (Finset.mem_insert_self ..))
    have same : {d} ∪ S = insert d S := Finset.singleton_union _ _
    simpa [same, h, Multiset.replicate_succ, Multiset.singleton_add] using
      join_jumps (same.symm ▸ hs) (Finset.disjoint_singleton_left.mpr h) ha hb

end TwoHams
end

/- Triples -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

private def triangle {V : Type*} {G : SimpleGraph V} {u v w : V}
    (a : G.Adj u v) (b : G.Adj v w) (c : G.Adj w u) : Cycle G where
  base := u
  walk := .cons a (.cons b (.cons c .nil))
  isCycle := by
    have uv := a.ne
    have vw := b.ne
    have wu := c.ne
    rw [Walk.isCycle_def, Walk.isTrail_def]
    simp [Walk.edges_cons, Walk.support_cons, *]
    tauto

theorem difference_triple {n a b c : ℕ} [NeZero n] (short : Short n {a,b,c})
    (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) (u v w A B C : Fin n)
    (ea : s(u,v) = stepEdge A a) (eb : s(v,w) = stepEdge B b)
    (ec : s(w,u) = stepEdge C c) :
    Realizes (Circulant n {a,b,c}) (Multiset.replicate n 3) := by
  let G := Circulant n {a,b,c}
  have uv : G.Adj u v := (circulant_edge_iff short _).mpr ⟨a,by simp,A,ea⟩
  have vw : G.Adj v w := (circulant_edge_iff short _).mpr ⟨b,by simp,B,eb⟩
  have wu : G.Adj w u := (circulant_edge_iff short _).mpr ⟨c,by simp,C,ec⟩
  let orig := fun d : ℕ => if d = a then A else if d = b then B else C
  apply develop short (triangle uv vw wu) orig
  intro e
  change e ∈ [s(u,v),s(v,w),s(w,u)] ↔ _
  simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
    Finset.mem_singleton]
  simp only [ea, eb, ec, orig]
  grind

theorem additive_triple {n a b : ℕ} [NeZero n] (ha : 0 < a) (hb : 0 < b)
    (ab : a ≠ b) (hs : 2*(a+b) < n) :
    Realizes (Circulant n {a,b,a+b}) (Multiset.replicate n 3) := by
  have short : Short n {a,b,a+b} := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    omega
  exact difference_triple short ab (by omega) (by omega)
    0 a (a+b : ℕ) 0 a 0 (by simp [stepEdge]) (by simp [stepEdge])
    (by simp [stepEdge])

end TwoHams
end

/- PrimeOrders -/
section
open SimpleGraph

namespace TwoHams

variable {n : ℕ} [NeZero n]

end TwoHams
end

/- EvenDiameter -/
section
open SimpleGraph
namespace TwoHams

variable {n : ℕ} [NeZero n]

def diameterMatching (n : ℕ) [NeZero n] : (completeGraph (Fin n)).Subgraph where
  verts := Set.univ
  Adj x y := (Circulant n {n/2}).Adj x y
  adj_sub := fun h => h.ne
  edge_vert := by simp
  symm := ⟨fun _ _ h => h.symm⟩

theorem diameterMatching_perfect (even : Even n) : (diameterMatching n).IsPerfectMatching := by
  obtain ⟨k,hk⟩ := even
  have hn := NeZero.pos n
  have half : n/2=k := by omega
  let d : Fin n := ⟨k,by omega⟩
  have dd : d+d=0 := by
    apply Fin.ext
    change (k+k)%n=0
    rw [← hk,Nat.mod_self]
  have nz : d ≠ 0 := by intro e; have : k=0 := congrArg Fin.val e; omega
  have adj (x y : Fin n) : (diameterMatching n).Adj x y ↔ y=x+d := by
    change (x≠y ∧ ((x-y).val ∈ ({n/2} : Finset ℕ) ∨ (y-x).val ∈ ({n/2} : Finset ℕ))) ↔ _
    simp only [Finset.mem_singleton,half]
    change (x≠y ∧ ((x-y).val=d.val ∨ (y-x).val=d.val)) ↔ _
    rw [←Fin.ext_iff,←Fin.ext_iff]
    constructor
    · rintro ⟨_,h|h⟩
      · have h' := sub_eq_iff_eq_add.mp h
        rw [h',add_comm d y,add_assoc,dd,add_zero]
      · rw [sub_eq_iff_eq_add.mp h,add_comm]
    · rintro rfl
      exact ⟨by simpa using nz, Or.inr (by abel)⟩
  rw [Subgraph.isPerfectMatching_iff]
  exact fun x => ⟨x+d,(adj _ _).mpr rfl,fun y h => (adj x y).mp h⟩

theorem short_jumps_eq_delete_diameter (even : Even n) :
    Circulant n (Finset.Icc 1 (n/2-1)) = completeGraph (Fin n) \ (diameterMatching n).spanningCoe := by
  obtain ⟨k,hk⟩ := even
  ext u v
  change (u ≠ v ∧ ((u-v).val ∈ Finset.Icc 1 (n/2-1) ∨ (v-u).val ∈ Finset.Icc 1 (n/2-1))) ↔
    u ≠ v ∧ ¬ (u ≠ v ∧ ((u-v).val ∈ ({n/2} : Finset ℕ) ∨ (v-u).val ∈ ({n/2} : Finset ℕ)))
  simp only [Finset.mem_Icc, Finset.mem_singleton]
  rcases lt_trichotomy u v with h|rfl|h
  · rw [Fin.coe_sub_iff_lt.mpr h, Fin.coe_sub_iff_le.mpr h.le]
    have := u.isLt
    have : u.val < v.val := h
    omega
  · simp
  · rw [Fin.coe_sub_iff_le.mpr h.le, Fin.coe_sub_iff_lt.mpr h]
    have := v.isLt
    have : v.val < u.val := h
    omega

end TwoHams
end

/- Tables -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

namespace Table

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

end Table

end TwoHams
end

/- ExceptionalPacking -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams

local instance (n : ℕ) [NeZero n] (S : Finset ℕ) : DecidableRel (Circulant n S).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ≠ _ ∧ (_ ∈ S ∨ _ ∈ S)))

private noncomputable def multiplier {n : ℕ} [NeZero n] (S T : Finset ℕ) (k : Fin n)
    (inj : ∀ x y : Fin n, k*x = k*y → x = y)
    (adj : ∀ x y, (Circulant n T).Adj (k*x) (k*y) ↔ (Circulant n S).Adj x y) :
    Circulant n S ≃g Circulant n T where
  toEquiv := Equiv.ofBijective (k*·) (Finite.injective_iff_bijective.mp fun _ _ => inj _ _)
  map_rel_iff' := adj _ _

end TwoHams
end

/- ExceptionalLists -/
section
open SimpleGraph

namespace TwoHams

private theorem sum_lt_of_optional {n : ℕ} {E : Multiset ℕ} (hn : 0 < n)
    (hc : E.card ≤ 1) (hb : ∀ k ∈ E, 6 ≤ k ∧ k < n) : E.sum < n := by
  by_cases hz : E = 0
  · simpa [hz] using hn
  · have hc' : E.card ≠ 0 := by simpa using hz
    obtain ⟨k,rfl⟩ := Multiset.card_eq_one.mp (show E.card = 1 by omega)
    simpa using (hb k (by simp)).2

end TwoHams
end

/- EvenException26 -/
section
open SimpleGraph Fin.NatCast
namespace TwoHams

def SmallEven (n : ℕ) [NeZero n] : Prop :=
  ∀ (w x y z l : ℕ) (E : Multiset ℕ), 3 ≤ w ∧ w ≤ 8 → 2*w+1 ≤ n → (w=7 → 20 ≤ n) →
    (l=0 ∨ w=3 ∧ l=1) → E.card ≤ 1 → (∀ k∈E, 6 ≤ k ∧ k<n) →
    (w=5 → E=0 → x%10≠5 ∨ y≠0 ∨ 2≤z) → (smallList n x y z l E).sum=w*n →
    Realizes (Circulant n (jumps w)) (smallList n x y z l E)

private theorem peel {n x y z i j w v : ℕ} [NeZero n]
    (sm : SmallEven n) (hn : 15 ≤ n) (ww : (w = 3 ∧ v = 4) ∨ (w = 4 ∧ v = 3))
    (E : Multiset ℕ) (hc : E.card ≤ 1) (hb : ∀ k ∈ E, 6 ≤ k ∧ k < n)
    (hi : i ≤ x) (hj : j ≤ y) (one : 3*i+4*j = w*n)
    (tot : (smallList n x y z 0 E).sum = 7*n) :
    ∃ a b, smallList n x y z 0 E = a+b ∧
      Realizes (Circulant n (jumps w)) a ∧ Realizes (Circulant n (jumps v)) b := by
  let A := smallList n i j 0 0 0
  let B := smallList n (x-i) (y-j) z 0 E
  have split : smallList n x y z 0 E = A+B := by
    dsimp [A,B,smallList,parts,rep]
    nth_rw 1 [show x = i+(x-i) by omega]
    nth_rw 1 [show y = j+(y-j) by omega]
    simp only [Multiset.replicate_add]
    abel
  have sA : A.sum = w*n := by simpa [A,smallList] using one
  refine ⟨A,B,split,sm _ _ _ _ 0 _ ⟨by omega,by omega⟩
    (by omega) (by omega) (.inl rfl) (by simp) (by simp) (by omega) sA,
    sm _ _ _ _ 0 _ ⟨by omega,by omega⟩ (by omega)
      (by omega) (.inl rfl) hc hb (by omega) ?_⟩
  rw [split, Multiset.sum_add, sA] at tot
  change B.sum = v*n
  rcases ww with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

private theorem partition_seven {n x y z : ℕ} [NeZero n]
    (sm : SmallEven n) (order : n = 26) (E : Multiset ℕ) (hz : z ≤ 2)
    (hc : E.card ≤ 1) (hb : ∀ k ∈ E, 6 ≤ k ∧ k < n)
    (tot : (smallList n x y z 0 E).sum = 7*n) :
    ∃ a b, smallList n x y z 0 E = a+b ∧
      Realizes (Circulant n (jumps 3)) a ∧ Realizes (Circulant n (jumps 4)) b := by
  have hn : 15 ≤ n := by omega
  by_cases hx : n ≤ x
  · exact peel sm hn (Or.inl ⟨rfl,rfl⟩) E hc hb hx (Nat.zero_le y) (by omega) tot
  by_cases hy : n ≤ y
  · obtain ⟨a,b,hs,ha,hb'⟩ := peel sm hn (Or.inr ⟨rfl,rfl⟩) E hc hb
      (Nat.zero_le x) hy (by omega) tot
    exact ⟨b,a,hs.trans (add_comm ..),hb',ha⟩
  have e := sum_lt_of_optional (show 0 < n by omega) hc hb
  have total := tot
  simp [smallList] at total
  subst n
  exact peel (i := 2) (j := 18) sm hn (Or.inl ⟨rfl,rfl⟩) E hc hb
    (by omega) (by omega) (by decide) tot

local instance (S : Finset ℕ) : DecidableRel (Circulant 26 S).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ≠ _ ∧ (_ ∈ S ∨ _ ∈ S)))

theorem specialcase2_even (sm : SmallEven 26) {x y z : ℕ} (E : Multiset ℕ)
    (hz : z ≤ 2) (hc : E.card ≤ 1) (hb : ∀ k ∈ E, 6 ≤ k ∧ k < 26)
    (tot : (smallList 26 x y z 0 E).sum = 7*26) :
    Realizes (completeGraph (Fin 26) \ (diameterMatching 26).spanningCoe)
      (smallList 26 x y z 0 E + bulk 26 1 0 0 2) := by
  obtain ⟨a,b,hs,ha,hb'⟩ := partition_seven sm rfl E hz hc hb tot
  rw [hs,← short_jumps_eq_delete_diameter (by decide)]
  let A := jumps 3
  let B : Finset ℕ := {5,6,10,11}
  let T : Finset ℕ := {4,8,12}
  let H : Finset ℕ := {7,9}
  have placed : Realizes (Circulant 26 B) b := relabel
    (multiplier (jumps 4) B (5 : Fin 26) (by decide) (by decide)) hb'
  have tri : Realizes (Circulant 26 T) (rep 26 3) :=
    additive_triple (a:=4) (b:=8) (by decide) (by decide) (by decide) (by decide)
  have ham := coprime_hams (n:=26) H (by unfold Short; decide) (by decide)
  have left := join_jumps (S:=A) (T:=B) (by unfold Short; decide : Short 26 (A ∪ B)) (by decide) ha placed
  have right := join_jumps (by unfold Short; decide : Short 26 (T ∪ H)) (by decide : Disjoint T H) tri ham
  have both := join_jumps (by unfold Short; decide : Short 26 ((A ∪ B) ∪ (T ∪ H))) (by decide) left right
  rw [show (A ∪ B) ∪ (T ∪ H)=Finset.Icc 1 (26/2-1) by decide] at both
  simpa only [show H.card=2 by decide,bulk,parts,rep,Nat.one_mul,Nat.zero_mul,
    Multiset.replicate_zero,add_zero] using both

end TwoHams
end

namespace TwoHams
open SimpleGraph AlspachConjecture
variable {V : Type*} {G : SimpleGraph V}
theorem cover_matching {f₁ f₂ : Fintype V} {d₁ d₂ : DecidableEq V}
    {r₁ r₂ : DecidableRel G.Adj} {C : Multiset (Cycle G)}
    (h : @IsCycleDecomposition V f₁ d₁ G r₁ C) : @IsCycleDecomposition V f₂ d₂ G r₂ C := by
  have hf : f₂ = f₁ := Subsingleton.elim _ _
  have hd : d₂ = d₁ := Subsingleton.elim _ _
  have hr : r₂ = r₁ := Subsingleton.elim _ _
  subst f₂ d₂ r₂
  exact h
end TwoHams

open SimpleGraph AlspachConjecture TwoHams
open scoped Classical

theorem stepH4 : OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1.H4 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1.H4]
  intro n ev hn inst sm eq x y z E hz hc hb wt
  subst n
  refine ⟨diameterMatching 26,diameterMatching_perfect (by decide),?_⟩
  obtain ⟨C,cover,size⟩ := specialcase2_even sm E hz hc hb wt
  refine ⟨C,cover_matching cover,?_⟩
  simpa only [TwoHams.bulk,TwoHams.smallList,parts,rep,Nat.one_mul,Nat.zero_mul] using size

end Isol4

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1.H2 :=
  OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1.main Isol1.stepH1 Isol2.stepH2 Isol3.stepH3 Isol4.stepH4
