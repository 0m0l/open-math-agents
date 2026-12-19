/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @SudharsanAnimations (upstream commit 1a852c43f96f72893676315fec02a4fa94766bff).
Proof from @bufoproover (PR #201393, commit 5506b5607e98fd48f5206d10fb100523f7261e74).
Source: https://github.com/bufoproover/open-math-agents/blob/5506b5607e98fd48f5206d10fb100523f7261e74/proofs/mo-463222.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_463222

namespace Pair463
open scoped BigOperators
abbrev E := Fin 15
abbrev V := Fin 16 → ℝ

def star (i : Fin 6) : Finset E :=
  ![{0,1,2,3,4}, {0,5,6,7,8}, {1,5,9,10,11}, {2,6,9,12,13}, {3,7,10,12,14}, {4,8,11,13,14}] i
def matchg (i : Fin 15) : Finset E :=
  ![{0,9,14}, {0,10,13}, {0,11,12}, {1,6,14}, {1,7,13}, {1,8,12}, {2,5,14}, {2,7,11}, {2,8,10}, {3,5,13}, {3,6,11}, {3,8,9}, {4,5,12}, {4,6,10}, {4,7,9}] i

theorem star_match (i : Fin 6) (j : Fin 15) : ∃ e, star i ∩ matchg j = {e} := by
  revert i j
  decide

theorem star_cover (e : E) : ∃ i, e ∈ star i := by
  revert e
  decide

theorem match_cover (e : E) : ∃ j, e ∈ matchg j := by
  revert e
  decide

theorem star_sum (f : E → ℝ) : ∑ i : Fin 6, ∑ e ∈ star i, f e = 2 * ∑ e, f e := by
  simp [Fin.sum_univ_succ, star, Finset.sum_insert]
  ring

def signs (x : E → ℝ) : Prop := ∀ e, x e = 1 ∨ x e = -1

theorem ones : signs (fun _ => 1) := fun _ => Or.inl rfl

theorem signs_neg {x : E → ℝ} (hx : signs x) : signs (fun e => -x e) := by
  intro e
  rcases hx e with h|h <;> simp [h]

noncomputable def mid : V := Pi.single 0 1
noncomputable def unit (e : E) : V := Pi.single e.succ 1
noncomputable def point (s : Finset E) (x : E → ℝ) : V := mid + ∑ e ∈ s, x e • unit e
noncomputable def test (s : Finset E) (x : E → ℝ) : V := (1/2 : ℝ) • point s x

abbrev bit := OMA.S_mo_463222.ZeroOne

noncomputable def pair (p : V) : V →ₗ[ℝ] ℝ :=
  ∑ i : Fin 16, p i • LinearMap.proj i

theorem pair_apply (p q : V) : pair p q = dotProduct p q := by
  simp [pair, dotProduct]

theorem pair_comm (p q : V) : pair p q = pair q p := by
  simp only [pair_apply, dotProduct, mul_comm]

theorem pair_single (p : V) (i : Fin 16) : pair p (Pi.single i 1) = p i := by
  classical
  simp [pair_apply, dotProduct, Pi.single_apply, mul_ite]

theorem pair_point (s : Finset E) (x : E → ℝ) (p : V) :
    pair p (point s x) = p 0 + ∑ e ∈ s, x e * p e.succ := by
  simp [point, mid, unit, pair_single, smul_eq_mul]

theorem point_head (s : Finset E) (x : E → ℝ) : point s x 0 = 1 := by
  simp [point, mid, unit, Fin.succ_ne_zero, Pi.smul_apply]

theorem point_edge (s : Finset E) (x : E → ℝ) (e : E) :
    point s x e.succ = if e ∈ s then x e else 0 := by
  classical
  simp [point, mid, unit, Pi.single_apply, Fin.succ_ne_zero, Pi.smul_apply, mul_ite]

theorem pair_test (s : Finset E) (x : E → ℝ) (p : V) :
    pair p (test s x) = (1/2 : ℝ) * p 0 + ∑ e ∈ s, x e * (p e.succ / 2) := by
  simp [test, pair_point, Finset.mul_sum, mul_add, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem decomp (p : V) : p = p 0 • mid + ∑ e : E, p e.succ • unit e := by
  funext i
  refine Fin.cases ?_ (fun e => ?_) i
  · simp [mid, unit, Fin.succ_ne_zero, Pi.smul_apply]
  · simp [mid, unit, Pi.single_apply, Fin.succ_ne_zero, Pi.smul_apply, mul_ite]

theorem signed_abs (s : Finset E) (f : E → ℝ) (c : ℝ)
    (h : ∀ x, signs x → bit (c + ∑ e ∈ s, x e * f e)) :
    ((c = 0 ∨ c = 1) ∧ ∑ e ∈ s, |f e| = 0) ∨ (c = 1/2 ∧ ∑ e ∈ s, |f e| = 1/2) := by
  let x : E → ℝ := fun e => if 0 ≤ f e then 1 else -1
  have hx : signs x := by intro e; dsimp [x]; split <;> simp
  have he (e : E) : x e * f e = |f e| := by
    dsimp [x]; split <;> simp_all [abs_of_nonneg, abs_of_neg, lt_of_not_ge]
  have hn (e : E) : -x e * f e = -|f e| := by rw [neg_mul, he]
  have h₁ := h x hx
  have h₂ := h (fun e => -x e) (signs_neg hx)
  simp only [he] at h₁
  simp only [hn, Finset.sum_neg_distrib] at h₂
  have hn₀ : 0 ≤ ∑ e ∈ s, |f e| := Finset.sum_nonneg fun e _ => abs_nonneg _
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
  · exact Or.inl ⟨Or.inl (by linarith), by linarith⟩
  · exfalso; linarith
  · exact Or.inr ⟨by linarith, by linarith⟩
  · exact Or.inl ⟨Or.inr (by linarith), by linarith⟩

theorem signed_coeff (s : Finset E) (f : E → ℝ) (c : ℝ)
    (h : ∀ x, signs x → bit (c + ∑ e ∈ s, x e * f e)) (e : E) (he : e ∈ s) :
    f e = 0 ∨ f e = 1/2 ∨ f e = -1/2 := by
  let x : E → ℝ := fun j => if j = e then -1 else 1
  have hx : signs x := by intro j; dsimp [x]; split <;> simp
  have h₁ := h (fun _ => 1) ones
  have h₂ := h x hx
  rw [← Finset.sum_erase_add _ _ he] at h₁ h₂
  have hh : (∑ j ∈ s.erase e, x j * f j) = ∑ j ∈ s.erase e, (1 : ℝ) * f j := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [x, (Finset.mem_erase.mp hj).1]
  rw [hh] at h₂
  have xe : x e = -1 := by simp [x]
  rw [xe] at h₂
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
  · left; linarith
  · right; right; linarith
  · right; left; linarith
  · left; linarith

theorem signed_span (S : Submodule ℝ V) (s : Finset E)
    (h : ∀ x, signs x → point s x ∈ S) : mid ∈ S ∧ ∀ e ∈ s, unit e ∈ S := by
  have hp := h (fun _ => 1) ones
  have hn := h (fun _ => -1) (fun _ => Or.inr rfl)
  simp only [point, one_smul, neg_smul, Finset.sum_neg_distrib] at hp hn
  constructor
  · have hh := S.add_mem hp hn
    have he : (mid + ∑ e ∈ s, unit e) + (mid + -∑ e ∈ s, unit e) = (2 : ℝ) • mid := by
      rw [two_smul]; abel
    rw [he] at hh
    simpa [smul_smul] using S.smul_mem (1/2 : ℝ) hh
  · intro e he
    let x : E → ℝ := fun j => if j = e then -1 else 1
    have hx : signs x := by intro j; dsimp [x]; split <;> simp
    have hn := h x hx
    unfold point at hn
    rw [← Finset.sum_erase_add _ _ he] at hp hn
    have hh : (∑ j ∈ s.erase e, x j • unit j) = ∑ j ∈ s.erase e, unit j := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [x, (Finset.mem_erase.mp hj).1]
    rw [hh] at hn
    have xe : x e = -1 := by simp [x]
    rw [xe, neg_smul, one_smul] at hn
    have hh' := S.sub_mem hp hn
    have eq : (mid + ((∑ j ∈ s.erase e, unit j) + unit e)) -
        (mid + ((∑ j ∈ s.erase e, unit j) + -unit e)) = (2 : ℝ) • unit e := by
      rw [two_smul]; abel
    rw [eq] at hh'
    simpa [smul_smul] using S.smul_mem (1/2 : ℝ) hh'

theorem triangle (f : E → ℝ) (hf : ∀ e, bit (f e))
    (hh : ∀ j, ∑ e ∈ matchg j, f e = 1) : f 0 + f 1 + f 5 = 0 ∨ f 0 + f 1 + f 5 = 2 := by
  have hn (e : E) : 0 ≤ f e := by rcases hf e with he|he <;> simp [he]
  have h0 := hh 0
  have h1 := hh 1
  have h2 := hh 2
  have h3 := hh 3
  have h4 := hh 4
  have h5 := hh 5
  have h6 := hh 6
  have h7 := hh 7
  have h8 := hh 8
  have h9 := hh 9
  have h10 := hh 10
  have h11 := hh 11
  have h12 := hh 12
  have h13 := hh 13
  have h14 := hh 14
  simp [matchg, Finset.sum_insert] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have sum : f 0 + f 1 + f 5 + (f 12 + f 13 + f 14) = 2 := by linarith
  rcases hf 0 with h|h <;> rcases hf 1 with k|k <;> rcases hf 5 with l|l <;>
    first | (left; linarith only [h,k,l]) | (right; linarith only [h,k,l]) |
      (exfalso; linarith [hn 2, hn 3, hn 4, hn 6, hn 7, hn 8, hn 9, hn 10, hn 11, hn 12, hn 13, hn 14])

noncomputable def B₀ : Set V := {b | b = mid ∨ ∃ (j : Fin 15) (x : E → ℝ), signs x ∧ b = test (matchg j) x}
noncomputable def A : Set V := {p | ∀ b ∈ B₀, bit (pair p b)}
noncomputable def B : Set V := {b | ∀ p ∈ A, bit (pair p b)}

theorem subpolar : B₀ ⊆ B := fun b hb _ hp => hp b hb

theorem star_mem (i : Fin 6) {x : E → ℝ} (hx : signs x) : point (star i) x ∈ A := by
  intro b hb
  rcases hb with rfl | ⟨j, y, hy, rfl⟩
  · rw [mid, pair_single, point_head]; exact Or.inr rfl
  · obtain ⟨e, he⟩ := star_match i j
    have hm : e ∈ star i ∧ e ∈ matchg j := Finset.mem_inter.mp (by rw [he]; simp)
    rw [pair_test, point_head, Finset.sum_eq_single e]
    · rw [point_edge, if_pos hm.1]
      rcases hx e with h|h <;> rcases hy e with k|k <;> norm_num [OMA.S_mo_463222.ZeroOne, h, k]
    · intro a ha hne
      have hs : a ∉ star i := fun hh => hne (Finset.mem_singleton.mp (he ▸ Finset.mem_inter.mpr ⟨hh,ha⟩))
      simp [point_edge, hs]
    · exact fun h => (h hm.2).elim

theorem span_full (S : Submodule ℝ V) (h₀ : mid ∈ S) (h₁ : ∀ e, unit e ∈ S) : S = ⊤ := by
  apply top_unique
  intro p _
  nth_rw 1 [decomp p]
  exact S.add_mem (S.smul_mem _ h₀) (S.sum_mem fun e _ => S.smul_mem _ (h₁ e))

theorem spanA : Submodule.span ℝ A = ⊤ := by
  let S := Submodule.span ℝ A
  have hh (i : Fin 6) := signed_span S (star i) (fun x hx => Submodule.subset_span (star_mem i hx))
  apply span_full S (hh 0).1
  intro e
  obtain ⟨i, hi⟩ := star_cover e
  exact (hh i).2 e hi

theorem spanB : Submodule.span ℝ B = ⊤ := by
  let S := Submodule.span ℝ B
  have hh (j : Fin 15) : mid ∈ S ∧ ∀ e ∈ matchg j, unit e ∈ S := by
    apply signed_span
    intro x hx
    have hm : test (matchg j) x ∈ S := Submodule.subset_span (subpolar (Or.inr ⟨j,x,hx,rfl⟩))
    simpa [test, smul_smul] using S.smul_mem (2 : ℝ) hm
  apply span_full S (hh 0).1
  intro e
  obtain ⟨j, hj⟩ := match_cover e
  exact (hh j).2 e hj

theorem maximal : OMA.S_mo_463222.MaximalPair 16 A B := by
  refine ⟨spanA, spanB, ?_, ?_⟩
  · ext p
    constructor
    · intro hp b hb
      rw [← pair_apply, pair_comm]
      exact hb p hp
    · intro hp b hb
      rw [pair_comm, pair_apply]
      exact hp b (subpolar hb)
  · ext b
    constructor
    · intro hb p hp
      rw [← pair_apply, pair_comm]
      exact hb p hp
    · intro hb p hp
      rw [pair_comm, pair_apply]
      exact hb p hp

def intVal (r : ℝ) : Prop := ∃ z : ℤ, (z : ℝ) = r

theorem val_bit {r : ℝ} (h : bit r) : intVal r := by
  rcases h with rfl|rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩

theorem val_add {x y : ℝ} (hx : intVal x) (hy : intVal y) : intVal (x+y) := by
  obtain ⟨m, rfl⟩ := hx
  obtain ⟨n, rfl⟩ := hy
  exact ⟨m+n, by simp⟩

theorem val_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ s, intVal (f i)) :
    intVal (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact val_bit (Or.inl (by simp))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact val_add (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem val_closure {S : Set V} (b : V →ₗ[ℝ] ℝ)
    (h : ∀ x ∈ S, intVal (b x)) {x : V} (hx : x ∈ AddSubgroup.closure S) : intVal (b x) := by
  induction hx using AddSubgroup.closure_induction with
  | mem y hy => exact h y hy
  | zero => exact val_bit (Or.inl (map_zero b))
  | add x y _ _ hx hy => simpa only [map_add] using val_add hx hy
  | neg y _ hy =>
    obtain ⟨z,hz⟩ := hy
    exact ⟨-z, by rw [Int.cast_neg, hz, map_neg]⟩

noncomputable def halfTri : V →ₗ[ℝ] ℝ :=
  (1/2 : ℝ) • ((LinearMap.proj (0 : E).succ : V →ₗ[ℝ] ℝ) +
    (LinearMap.proj (1 : E).succ : V →ₗ[ℝ] ℝ) + (LinearMap.proj (5 : E).succ : V →ₗ[ℝ] ℝ))

theorem halfTri_apply (p : V) :
    halfTri p = (1/2 : ℝ) * (p (0 : E).succ + p (1 : E).succ + p (5 : E).succ) := by
  simp [halfTri, smul_eq_mul, mul_add]

noncomputable def witness : V := fun _ => 1

theorem A_integral (p : V) (hp : p ∈ A) : intVal (halfTri p) := by
  have ht : bit (p 0) := by
    simpa only [mid, pair_single] using hp mid (Or.inl rfl)
  have hh (j : Fin 15) : ∀ x, signs x → bit ((1/2 : ℝ) * p 0 + ∑ e ∈ matchg j, x e * (p e.succ / 2)) := by
    intro x hx
    rw [← pair_test]
    exact hp _ (Or.inr ⟨j,x,hx,rfl⟩)
  have hs (j : Fin 15) : ∑ e ∈ matchg j, |p e.succ| = p 0 := by
    have hs := signed_abs (matchg j) (fun e => p e.succ / 2) ((1/2 : ℝ) * p 0) (hh j)
    have hx (e : E) : |p e.succ / 2| = (1/2 : ℝ) * |p e.succ| := by
      rw [abs_div, abs_of_pos (show 0 < (2 : ℝ) by norm_num)]
      ring
    simp only [hx, ← Finset.mul_sum] at hs
    rcases ht with h|h <;> rcases hs with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h] at *
    · linarith
    · exfalso; linarith
    · rcases h₁ with h₁|h₁ <;> exfalso <;> linarith
    · linarith
  have he (e : E) : p e.succ = 0 ∨ p e.succ = 1 ∨ p e.succ = -1 := by
    obtain ⟨j,hj⟩ := match_cover e
    rcases signed_coeff (matchg j) (fun e => p e.succ / 2) _ (hh j) e hj with h|h|h
    · left; linarith
    · right; left; linarith
    · right; right; linarith
  have hd (e : E) : intVal ((p e.succ - |p e.succ|)/2) := by
    rcases he e with h|h|h
    · exact ⟨0, by norm_num [h]⟩
    · exact ⟨0, by norm_num [h]⟩
    · exact ⟨-1, by norm_num [h]⟩
  have hu : intVal ((|p (0 : E).succ| + |p (1 : E).succ| + |p (5 : E).succ|) / 2) := by
    rcases ht with ht|ht
    · have hz (e : E) : |p e.succ| = 0 := by
        obtain ⟨j,hj⟩ := match_cover e
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => abs_nonneg (p e.succ))).1 ((hs j).trans ht) e hj
      exact ⟨0, by rw [hz 0, hz 1, hz 5]; norm_num⟩
    · have hf (e : E) : bit |p e.succ| := by rcases he e with h|h|h <;> simp [OMA.S_mo_463222.ZeroOne, h]
      rcases triangle _ hf (fun j => (hs j).trans ht) with h|h
      · exact ⟨0, by rw [h]; norm_num⟩
      · exact ⟨1, by rw [h]; norm_num⟩
  have h := val_add (val_add (val_add hu (hd 0)) (hd 1)) (hd 5)
  convert h using 1
  rw [halfTri_apply]
  ring

theorem B_integral (b : V) (hb : b ∈ B) : intVal (pair witness b) := by
  have hh (i : Fin 6) : ∀ x, signs x → bit (b 0 + ∑ e ∈ star i, x e * b e.succ) := by
    intro x hx
    rw [← pair_point, pair_comm]
    exact hb _ (star_mem i hx)
  have ev : pair witness b = b 0 + ∑ e : E, b e.succ := by
    rw [pair_apply, dotProduct, Fin.sum_univ_succ]
    simp [witness]
  rcases signed_abs (star 0) _ _ (hh 0) with ⟨hc,_⟩|⟨hc,_⟩
  · have hs (i : Fin 6) : ∑ e ∈ star i, |b e.succ| = 0 := by
      rcases signed_abs (star i) _ _ (hh i) with ⟨_,h⟩|⟨h,_⟩
      · exact h
      · rcases hc with k|k <;> exfalso <;> linarith
    have hz (e : E) : b e.succ = 0 := by
      obtain ⟨i,hi⟩ := star_cover e
      exact abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun e _ => abs_nonneg (b e.succ))).1 (hs i) e hi)
    rw [ev]
    simpa [hz] using val_bit hc
  · have hs (i : Fin 6) : ∑ e ∈ star i, |b e.succ| = 1/2 := by
      rcases signed_abs (star i) _ _ (hh i) with ⟨h,_⟩|⟨_,h⟩
      · rcases h with h|h <;> exfalso <;> linarith
      · exact h
    have ht := star_sum (fun e => |b e.succ|)
    simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
    norm_num at ht
    have hint : intVal (∑ e : E, (b e.succ - |b e.succ|)) := by
      apply val_sum
      intro e _
      obtain ⟨i,hi⟩ := star_cover e
      rcases signed_coeff (star i) _ _ (hh i) e hi with h|h|h
      · exact ⟨0, by norm_num [h]⟩
      · exact ⟨0, by norm_num [h]⟩
      · exact ⟨-1, by norm_num [h]⟩
    have h := val_add (x := (2 : ℝ)) ⟨2,by norm_num⟩ hint
    convert h using 1
    rw [ev, Finset.sum_sub_distrib, hc]
    linarith

abbrev M := AddSubgroup.closure B

noncomputable def evalW : M →+ ℝ where
  toFun q := pair witness (q : V)
  map_zero' := map_zero _
  map_add' _ _ := map_add _ _ _

theorem eval_int (q : M) : intVal (evalW q) :=
  val_closure (pair witness) B_integral q.property

noncomputable def evalZ : M →+ ℤ where
  toFun q := (eval_int q).choose
  map_zero' := by
    apply Int.cast_injective (α := ℝ)
    simpa only [map_zero, Int.cast_zero] using (eval_int 0).choose_spec
  map_add' x y := by
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_add, (eval_int (x+y)).choose_spec, (eval_int x).choose_spec, (eval_int y).choose_spec, map_add]

theorem no_witness : witness ∉ AddSubgroup.closure A := by
  intro h
  obtain ⟨z,hz⟩ := val_closure halfTri A_integral h
  have h' : (z : ℝ) * 2 = 3 := by
    rw [halfTri_apply] at hz
    change (z : ℝ) = (1/2 : ℝ) * (1 + 1 + 1) at hz
    linarith
  have hz' : z * 2 = 3 := by exact_mod_cast h'
  omega

end Pair463

open Pair463 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_463222.main) := by
  intro h
  obtain ⟨p, hpA, hp⟩ := (h 16 A B maximal).2 evalZ
  have he (b : V) (hb : b ∈ B) : pair witness b = pair p b := by
    let q : M := ⟨b, AddSubgroup.subset_closure hb⟩
    have hh := (eval_int q).choose_spec.symm.trans (hp q)
    change pair witness b = dotProduct b p at hh
    rw [← pair_apply, pair_comm b p] at hh
    exact hh
  let F := pair witness - pair p
  have hk : Submodule.span ℝ B ≤ F.ker := by
    apply Submodule.span_le.mpr
    intro b hb
    change pair witness b - pair p b = 0
    rw [he b hb, sub_self]
  rw [spanB] at hk
  have hw : witness = p := by
    funext i
    have hh := hk (Submodule.mem_top (x := (Pi.single i 1 : V)))
    change pair witness (Pi.single i 1) - pair p (Pi.single i 1) = 0 at hh
    simpa only [pair_single, sub_eq_zero] using hh
  exact no_witness (hw.symm ▸ hpA)