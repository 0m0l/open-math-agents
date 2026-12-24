import OMAReductions.R_oeis_a022558_R1_H2_R1
import Mathlib
section
namespace OMA.R_oeis_a022558_R1_H2_R1_H3_R1
def H1 : Prop :=
  ∀ (u E : ℕ → ℕ → ℕ → ℤ),
    (∀ l m w : ℕ, u l m w = (Nat.card {p : Equiv.Perm (Fin (l + 1 + m)) //
        OMA.S_oeis_a022558.AvoidsPattern p ![2, 1, 4, 3] ∧
          OMA.S_oeis_a022558.AvoidsPattern p ![4, 1, 5, 2, 6, 3] ∧
          (∀ i : Fin (l + 1 + m), i.val = l + m → (p i).val = l) ∧
          (∀ i j : Fin (l + 1 + m), i < j → (p i).val < l → (p j).val < l → p i < p j) ∧
          (0 < l → ∀ i : Fin (l + 1 + m), i.val = 0 → (p i).val ≠ 0) ∧
          w ≤ l + 1 + m ∧ ∀ i j : Fin (l + 1 + m), i < j → j.val < w → p i < p j} : ℤ)) →
    (∀ k m w : ℕ, E k m w = (Nat.card {p : Equiv.Perm (Fin (k + 1 + m)) //
        OMA.S_oeis_a022558.AvoidsPattern p ![2, 1, 4, 3] ∧
          OMA.S_oeis_a022558.AvoidsPattern p ![4, 1, 5, 2, 6, 3] ∧
          (∀ i : Fin (k + 1 + m), i.val = k + m → (p i).val = k) ∧
          (∀ i j : Fin (k + 1 + m), i < j → (p i).val < k → (p j).val < k → p i < p j) ∧
          (∀ i j : Fin (k + 1 + m), j.val = i.val + 1 → (p i).val < k → k ≤ (p j).val) ∧
          (∀ i : Fin (k + 1 + m), i.val = 0 → k ≤ (p i).val) ∧
          (∀ i : Fin (k + 1 + m), i.val + 2 = k + 1 + m → k ≤ (p i).val) ∧
          w ≤ k + 1 + m ∧ ∀ i j : Fin (k + 1 + m), i < j → j.val < w → p i < p j} : ℤ)) →
    ∀ l m w : ℕ, 1 ≤ m →
      u l m w = ∑ k ∈ Finset.range (l + 1), ((l.choose k : ℕ) : ℤ) * E k m w
def H2 : Prop :=
  ∀ (h : ℕ → ℕ → ℤ) (E : ℕ → ℕ → ℕ → ℤ),
    (∀ n w : ℕ, h n w = (Nat.card {p : Equiv.Perm (Fin n) //
        OMA.S_oeis_a022558.AvoidsPattern p ![2, 1, 4, 3] ∧
          OMA.S_oeis_a022558.AvoidsPattern p ![4, 1, 5, 2, 6, 3] ∧
          w ≤ n ∧ ∀ i j : Fin (n), i < j → j.val < w → p i < p j} : ℤ)) →
    (∀ k m w : ℕ, E k m w = (Nat.card {p : Equiv.Perm (Fin (k + 1 + m)) //
        OMA.S_oeis_a022558.AvoidsPattern p ![2, 1, 4, 3] ∧
          OMA.S_oeis_a022558.AvoidsPattern p ![4, 1, 5, 2, 6, 3] ∧
          (∀ i : Fin (k + 1 + m), i.val = k + m → (p i).val = k) ∧
          (∀ i j : Fin (k + 1 + m), i < j → (p i).val < k → (p j).val < k → p i < p j) ∧
          (∀ i j : Fin (k + 1 + m), j.val = i.val + 1 → (p i).val < k → k ≤ (p j).val) ∧
          (∀ i : Fin (k + 1 + m), i.val = 0 → k ≤ (p i).val) ∧
          (∀ i : Fin (k + 1 + m), i.val + 2 = k + 1 + m → k ≤ (p i).val) ∧
          w ≤ k + 1 + m ∧ ∀ i j : Fin (k + 1 + m), i < j → j.val < w → p i < p j} : ℤ)) →
    ∀ k m w : ℕ,
      ∑ j ∈ Finset.range m, h (j + 1) 0 * E (k + 2) (m - j) w =
        ∑ j ∈ Finset.range m, (h (j + 2) 0 - 2 * h (j + 1) 0) * E (k + 1) (m - j) w
theorem alg_aux (f : ℕ → ℤ) (l : ℕ) :
    ∑ k ∈ Finset.range (l + 1), ((l.choose k : ℕ) : ℤ) * f k =
      f 0 + ∑ k ∈ Finset.range l, ((l.choose (k + 1) : ℕ) : ℤ) * f (k + 1) := by
  rw [Finset.sum_range_succ']
  simp [add_comm]
theorem alg (A B : ℕ → ℤ) (hAB : ∀ k, A (k + 1) + A (k + 2) = B (k + 1)) (l : ℕ) :
    ∑ k ∈ Finset.range (l + 2), (((l + 1).choose k : ℕ) : ℤ) * A k - (A 0 + A 1) =
      ∑ k ∈ Finset.range (l + 1), ((l.choose k : ℕ) : ℤ) * B k - B 0 := by
  have e1 := alg_aux A (l + 1)
  have e2 : ∑ k ∈ Finset.range (l + 1), (((l + 1).choose (k + 1) : ℕ) : ℤ) * A (k + 1) =
      ∑ k ∈ Finset.range (l + 1), ((l.choose k : ℕ) : ℤ) * A (k + 1) +
      ∑ k ∈ Finset.range (l + 1), ((l.choose (k + 1) : ℕ) : ℤ) * A (k + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Nat.choose_succ_succ']
    push_cast; ring
  have e3 : ∑ k ∈ Finset.range (l + 1), ((l.choose (k + 1) : ℕ) : ℤ) * A (k + 1) =
      ∑ k ∈ Finset.range l, ((l.choose (k + 1) : ℕ) : ℤ) * A (k + 1) := by
    rw [Finset.sum_range_succ]
    simp
  have e4 := alg_aux (fun k => A (k + 1)) l
  have e5 := alg_aux B l
  have e6 : ∑ k ∈ Finset.range l, ((l.choose (k + 1) : ℕ) : ℤ) * A (k + 1 + 1) +
      ∑ k ∈ Finset.range l, ((l.choose (k + 1) : ℕ) : ℤ) * A (k + 1) =
      ∑ k ∈ Finset.range l, ((l.choose (k + 1) : ℕ) : ℤ) * B (k + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← hAB k]; ring
  rw [e1, e2, e3, e4, e5]
  linarith [e6]
theorem main : H1 → H2 → OMA.R_oeis_a022558_R1_H2_R1.H3 := by
  intro h1 h2 h u hh hu l m w
  obtain ⟨E, hE⟩ : ∃ E : ℕ → ℕ → ℕ → ℤ, (∀ k m w : ℕ, E k m w = (Nat.card {p : Equiv.Perm (Fin (k + 1 + m)) //
        OMA.S_oeis_a022558.AvoidsPattern p ![2, 1, 4, 3] ∧
          OMA.S_oeis_a022558.AvoidsPattern p ![4, 1, 5, 2, 6, 3] ∧
          (∀ i : Fin (k + 1 + m), i.val = k + m → (p i).val = k) ∧
          (∀ i j : Fin (k + 1 + m), i < j → (p i).val < k → (p j).val < k → p i < p j) ∧
          (∀ i j : Fin (k + 1 + m), j.val = i.val + 1 → (p i).val < k → k ≤ (p j).val) ∧
          (∀ i : Fin (k + 1 + m), i.val = 0 → k ≤ (p i).val) ∧
          (∀ i : Fin (k + 1 + m), i.val + 2 = k + 1 + m → k ≤ (p i).val) ∧
          w ≤ k + 1 + m ∧ ∀ i j : Fin (k + 1 + m), i < j → j.val < w → p i < p j} : ℤ)) := ⟨_, fun _ _ _ => rfl⟩
  have H1' := h1 u E hu hE
  have H2' := h2 h E hh hE
  have hu' : ∀ l' j : ℕ, j ∈ Finset.range m →
      u l' (m - j) w = ∑ k ∈ Finset.range (l' + 1), ((l'.choose k : ℕ) : ℤ) * E k (m - j) w := by
    intro l' j hj
    rw [Finset.mem_range] at hj
    exact H1' l' (m - j) w (by omega)
  set A : ℕ → ℤ := fun k => ∑ j ∈ Finset.range m, h (j + 1) 0 * E k (m - j) w with hA
  set B : ℕ → ℤ := fun k => ∑ j ∈ Finset.range m, (h (j + 2) 0 - h (j + 1) 0) * E k (m - j) w with hB
  have hAB : ∀ k, A (k + 1) + A (k + 2) = B (k + 1) := by
    intro k
    simp only [hA, hB]
    rw [H2' k m w, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  have hL : ∑ j ∈ Finset.range m, h (j + 1) 0 * (u (l + 1) (m - j) w - u 1 (m - j) w) =
      ∑ k ∈ Finset.range (l + 2), (((l + 1).choose k : ℕ) : ℤ) * A k - (A 0 + A 1) := by
    simp only [hA, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [hu' (l + 1) j hj, hu' 1 j hj, show ∑ k ∈ Finset.range (1 + 1), ((Nat.choose 1 k : ℕ) : ℤ) * E k (m - j) w
      = E 0 (m - j) w + E 1 (m - j) w by simp [Finset.sum_range_succ], mul_sub, Finset.mul_sum, mul_add]
    congr 1
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hR : ∑ j ∈ Finset.range m, (h (j + 2) 0 - h (j + 1) 0) * (u l (m - j) w - u 0 (m - j) w) =
      ∑ k ∈ Finset.range (l + 1), ((l.choose k : ℕ) : ℤ) * B k - B 0 := by
    simp only [hB, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [hu' l j hj, hu' 0 j hj, show ∑ k ∈ Finset.range (0 + 1), ((Nat.choose 0 k : ℕ) : ℤ) * E k (m - j) w
      = E 0 (m - j) w by simp, mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hL, hR]
  exact alg A B hAB l
end OMA.R_oeis_a022558_R1_H2_R1_H3_R1
end
section
namespace LowRuns
open OMA.S_oeis_a022558
def skip (x i : ℕ) := if i < x then i else i+1
def dropAt (x i : ℕ) := if i ≤ x then i else i-1
variable {n l m w r x k : ℕ} {f g : ℕ → ℕ}
lemma skip_mono (x : ℕ) : StrictMono (skip x) := by
  intro a b h
  unfold skip
  split_ifs <;> omega
lemma drop_skip (x i : ℕ) : dropAt x (skip x i) = i := by
  unfold dropAt skip
  split_ifs <;> omega
lemma skip_drop {i : ℕ} (h : i ≠ x) : skip x (dropAt x i) = i := by
  unfold dropAt skip
  split_ifs <;> omega
def Avoid (n : ℕ) (f : ℕ → ℕ) (p : Fin k → ℕ) : Prop :=
  ¬ ∃ a : Fin k → ℕ, StrictMono a ∧ (∀ i, a i < n) ∧
    ∀ i j, f (a i) < f (a j) ↔ p i < p j
def Separated (p : Fin k → ℕ) : Prop :=
  ∀ i j, i.val+1 = j.val → p i < p j → ∃ t, p i < p t ∧ p t < p j
structure Pair (f g : ℕ → ℕ) (x r : ℕ) : Prop where
  atX : f x = r
  newX : g x = r
  rest : ∀ i, g (skip x i) = skip r (f i)
lemma Pair.next (a : Pair f g x r) : g (x+1) = r+1 := by
  simpa [skip, a.atX] using a.rest x
lemma Pair.collapse (a : Pair f g x r) (i : ℕ) :
    f (dropAt x i) = dropAt r (g i) := by
  by_cases hi : i = x
  · subst i; simp [dropAt,a.atX,a.newX]
  · rw [← drop_skip r (f (dropAt x i)), ← a.rest, skip_drop hi]
lemma Pair.avoid (a : Pair f g x r) (hx : x < n)
    {p : Fin k → ℕ} (hp : Separated p) (hf : ∀ i j, i < n → j < n → f i = f j → i = j)
    : Avoid n f p ↔ Avoid (n+1) g p := by
  constructor
  · intro h
    rintro ⟨b,hm,hn,he⟩
    have ex (i j : Fin k) (hi : b i = x) (hj : b j = x+1) : False := by
      have hij := hm.lt_iff_lt.mp (show b i < b j by omega)
      have heq : i.val+1 = j.val := by
        by_contra hh
        let t : Fin k := ⟨i.val+1,by omega⟩
        have h1 := hm (show i < t by change i.val < i.val+1; omega)
        have h2 := hm (show t < j by change i.val+1 < j.val; omega)
        omega
      have hlt := (he i j).mp (by rw [hi,hj,a.newX,a.next];omega)
      obtain ⟨t,ht,ht'⟩ := hp i j heq hlt
      have h1 := (he i t).mpr ht
      have h2 := (he t j).mpr ht'
      rw [hi,a.newX] at h1
      rw [hj,a.next] at h2
      omega
    have sm : StrictMono (fun i => dropAt x (b i)) := by
      intro i j hij
      have hlt := hm hij
      have H : ¬ (b i = x ∧ b j = x+1) := fun e => ex i j e.1 e.2
      dsimp [dropAt]
      split_ifs <;> omega
    have sb : ∀ i, dropAt x (b i) < n := by
      intro i
      have := hn i
      unfold dropAt; split <;> omega
    apply h
    refine ⟨_,sm,sb,?_⟩
    intro i j
    rw [← he]
    by_cases eq : i = j
    · simp [eq]
    have neq : f (dropAt x (b i)) ≠ f (dropAt x (b j)) :=
      fun e => eq (sm.injective (hf _ _ (sb i) (sb j) e))
    rw [a.collapse,a.collapse] at neq ⊢
    unfold dropAt at *
    split_ifs at neq ⊢ <;> omega
  · intro h
    rintro ⟨b,hm,hn,he⟩
    apply h
    refine ⟨_,(skip_mono x).comp hm,?_,?_⟩
    · intro i
      have := hn i
      simp only [Function.comp_apply,skip]
      split <;> omega
    · intro i j
      simp only [Function.comp_apply,a.rest,(skip_mono r).lt_iff_lt,he]
structure Good (l m w r : ℕ) (f : ℕ → ℕ) : Prop where
  bound : ∀ i, i < l+1+m → f i < l+1+m
  inj : Function.Injective f
  onto : Function.Surjective f
  tail : ∀ i, l+1+m ≤ i → f i = i
  a4 : Avoid (l+1+m) f ![2,1,4,3]
  a6 : Avoid (l+1+m) f ![4,1,5,2,6,3]
  last : f (l+m) = l
  lows : ∀ i j, i < j → f i ≤ l → f j ≤ l → f i < f j
  first : l < f 0
  gap : ∀ i, f i < r → l < f (i+1)
  width : w ≤ l+1+m
  inc : ∀ i j, i < j → j < w → f i < f j
lemma Good.pos (a : Good l m w r f) {i} (hi : f i ≤ l) : 0 < i ∧ i ≤ l+m := by
  have h := a.first
  by_cases hz : i = 0
  · subst i;omega
  by_cases hl : l+1+m ≤ i
  · rw [a.tail _ hl] at hi;omega
  omega
lemma Good.stop (a : Good l m w r f) (hx : f x ≤ l) : w ≤ x := by
  have p := (a.pos hx).1
  by_contra! h
  have := a.inc 0 x p h
  have := a.first
  omega
lemma skip_ne (x i : ℕ) : skip x i ≠ x := by
  unfold skip;split <;> omega
lemma split_index (x i : ℕ) : i = x ∨ ∃ t, i = skip x t := by
  by_cases h : i = x
  · exact .inl h
  exact .inr ⟨_,(skip_drop h).symm⟩
lemma Pair.bij (a : Pair f g x r) : Function.Bijective f ↔ Function.Bijective g := by
  constructor
  · rintro ⟨hi,hs⟩
    constructor
    · intro i j e
      rcases split_index x i with hi0|⟨u,hi0⟩ <;> subst i <;>
        rcases split_index x j with hj0|⟨v,hj0⟩ <;> subst j
      · rfl
      · rw [a.newX,a.rest] at e
        exact (skip_ne _ _ e.symm).elim
      · rw [a.rest,a.newX] at e
        exact (skip_ne _ _ e).elim
      · rw [a.rest,a.rest] at e
        exact congrArg _ (hi ((skip_mono _).injective e))
    · intro v
      rcases split_index r v with rfl|⟨j,rfl⟩
      · exact ⟨x,a.newX⟩
      obtain ⟨i,rfl⟩ := hs j
      exact ⟨_,a.rest i⟩
  · rintro ⟨hi,hs⟩
    constructor
    · intro i j e
      apply (skip_mono x).injective
      apply hi
      rw [a.rest,a.rest,e]
    · intro v
      obtain ⟨i,hi⟩ := hs (skip r v)
      exact ⟨dropAt x i,by rw [a.collapse,hi,drop_skip]⟩
lemma Pair.gaps (a : Pair f g x r) (hr : r ≤ l) :
    (∀ i, f i < r → l < f (i+1)) ↔ (∀ i, g i < r → l+1 < g (i+1)) := by
  have eq (i) : (g (skip x i) < r → l+1 < g (skip x i+1)) ↔
      (f i < r → l < f (i+1)) := by
    rw [a.rest]
    by_cases h : i+1 = x
    · have h' : skip x i+1 = x := by unfold skip;split <;> omega
      rw [h',a.newX,h,a.atX]
      unfold skip;split <;> omega
    · have h' : skip x i+1 = skip x (i+1) := by unfold skip;split_ifs <;> omega
      rw [h',a.rest]
      unfold skip;split_ifs <;> omega
  constructor
  · intro h i
    rcases split_index x i with rfl|⟨t,rfl⟩
    · rw [a.newX];omega
    exact (eq t).mpr (h t)
  · exact fun h i => (eq i).mp (h _)
lemma Pair.ups (a : Pair f g x r) (hr : r ≤ l) (h : Good l m w r f) :
    Good (l+1) m w r g := by
  have hx : 0 < x ∧ x ≤ l+m := h.pos (a.atX.le.trans hr)
  have hw := h.stop (a.atX.le.trans hr)
  have hb := a.bij.mp ⟨h.inj,h.onto⟩
  have hn : l+1+1+m = l+1+m+1 := by omega
  refine ⟨?_,hb.1,hb.2,?_,?_,?_,?_,?_,?_,(a.gaps hr).mp h.gap,by have := h.width;omega,?_⟩
  · intro i hi
    rcases split_index x i with rfl|⟨t,rfl⟩
    · rw [a.newX];omega
    rw [a.rest]
    have hh := h.bound t (by unfold skip at hi;split at hi <;> omega)
    unfold skip;split <;> omega
  · intro i hi
    have e : i = skip x (i-1) := by unfold skip;split <;> omega
    conv => lhs;arg 1;rw [e]
    rw [a.rest,h.tail _ (by omega)]
    unfold skip;split <;> omega
  · rw [hn];exact (a.avoid (by omega) (by unfold Separated;decide) (fun _ _ _ _ => @h.inj _ _)).mp h.a4
  · rw [hn];exact (a.avoid (by omega) (by unfold Separated;decide) (fun _ _ _ _ => @h.inj _ _)).mp h.a6
  · have e : l+1+m = skip x (l+m) := by unfold skip; split <;> omega
    rw [e,a.rest,h.last]
    unfold skip;split <;> omega
  · intro i j hij hi hj
    rcases split_index x i with hi0|⟨u,hi0⟩ <;> subst i <;> rcases split_index x j with hj0|⟨v,hj0⟩ <;> subst j
    · omega
    · rw [a.newX,a.rest]
      rw [a.rest] at hj
      have hv : f v ≤ l := by unfold skip at hj;split at hj <;> omega
      have hu : x ≤ v := by unfold skip at hij;split at hij <;> omega
      have ht : r ≤ f v := by
        rcases hu.eq_or_lt with e|lt
        · rw [← e,a.atX]
        exact le_of_lt (a.atX ▸ h.lows _ _ lt (a.atX.le.trans hr) hv : r < f v)
      unfold skip;split <;> omega
    · rw [a.rest,a.newX]
      rw [a.rest] at hi
      have hu : f u ≤ l := by unfold skip at hi;split at hi <;> omega
      have ht := h.lows u x (by unfold skip at hij;split at hij <;> omega) hu (a.atX.le.trans hr)
      rw [a.atX] at ht
      unfold skip;split <;> omega
    · rw [a.rest] at hi hj
      rw [a.rest,a.rest]
      exact (skip_mono _) (h.lows _ _ ((skip_mono _).lt_iff_lt.mp hij)
        (by unfold skip at hi;split at hi <;> omega) (by unfold skip at hj;split at hj <;> omega))
  · have ht := a.rest 0
    rw [show skip x 0 = 0 by unfold skip;split <;> omega] at ht
    rw [ht];have := h.first;unfold skip;split <;> omega
  · intro i j hij hj
    have q := a.rest i
    have t := a.rest j
    rw [show skip x i = i by unfold skip;split <;> omega] at q
    rw [show skip x j = j by unfold skip;split <;> omega] at t
    rw [q,t]; exact (skip_mono _) (h.inc i j hij hj)
lemma Pair.down (a : Pair f g x r) (hr : r ≤ l) (h : Good (l+1) m w r g) :
    Good l m w r f := by
  have hx := h.pos (a.newX.le.trans (show r ≤ l+1 by omega))
  have hx' := h.pos (a.next.le.trans (show r+1 ≤ l+1 by omega))
  have hw := h.stop (a.newX.le.trans (show r ≤ l+1 by omega))
  have hb := a.bij.mpr ⟨h.inj,h.onto⟩
  have hn : l+1+1+m = l+1+m+1 := by omega
  refine ⟨?_,hb.1,hb.2,?_,?_,?_,?_,?_,?_,(a.gaps hr).mpr h.gap,by omega,?_⟩
  · intro i hi
    have hh := h.bound (skip x i) (by unfold skip;split <;>omega)
    rw [a.rest] at hh
    unfold skip at hh;split at hh <;> omega
  · intro i hi
    have hh := h.tail (skip x i) (by unfold skip;split <;>omega)
    rw [a.rest] at hh
    unfold skip at hh;split_ifs at hh <;> omega
  · apply (a.avoid (by omega) (by unfold Separated; decide) (fun _ _ _ _ => @hb.1 _ _)).mpr
    rw [← hn];exact h.a4
  · apply (a.avoid (by omega) (by unfold Separated; decide) (fun _ _ _ _ => @hb.1 _ _)).mpr
    rw [← hn];exact h.a6
  · have ht := a.rest (l+m)
    rw [show skip x (l+m) = l+1+m by unfold skip;split <;> omega,h.last] at ht
    unfold skip at ht;split at ht <;> omega
  · intro i j hij hi hj
    have H := h.lows _ _ (skip_mono x hij)
      (by rw [a.rest];unfold skip;split <;> omega) (by rw [a.rest];unfold skip;split <;> omega)
    rw [a.rest,a.rest] at H
    exact (skip_mono r).lt_iff_lt.mp H
  · have ht := a.rest 0
    rw [show skip x 0 = 0 by unfold skip;split <;> omega] at ht
    have H := h.first
    rw [ht] at H;unfold skip at H;split at H <;> omega
  · intro i j hij hj
    have H := h.inc _ _ (skip_mono x hij) (by unfold skip;split <;>omega)
    rw [a.rest,a.rest] at H
    exact (skip_mono r).lt_iff_lt.mp H
lemma Good.failure (h : Good (l+1) m w r g) (hr : r ≤ l) (hx : g x = r) :
    ¬ Good (l+1) m w (r+1) g ↔ g (x+1) = r+1 := by
  constructor
  · intro hn
    have he : g (x+1) ≤ l+1 := by
      by_contra! hg
      apply hn
      refine {h with gap := ?_}
      intro i hi
      rcases (show g i < r ∨ g i = r by omega) with hh|hh
      · exact h.gap i hh
      rw [h.inj (hh.trans hx.symm)];exact hg
    have hl := h.lows x (x+1) (by omega) (by omega) he
    obtain ⟨i,hi⟩ := h.onto (r+1)
    by_cases p : i < x
    · have := h.lows i x p (by omega) (by omega);omega
    by_cases q : x+1 < i
    · have := h.lows (x+1) i q he (by omega);omega
    rcases (show i=x ∨ i=x+1 by omega) with rfl|rfl <;> omega
  · intro he H
    have := H.gap x (by omega)
    omega
lemma Good.weaken (h : Good l m w (r+1) f) : Good l m w r f :=
  {h with gap := fun i hi => h.gap i (by omega)}
def Bad (l m w r : ℕ) (g : ℕ → ℕ) :=
  Good (l+1) m w r g ∧ ¬ Good (l+1) m w (r+1) g
lemma extend (h : Good l m w r f) (hr : r ≤ l) :
    ∃ g, Bad l m w r g ∧ ∃ x, Pair f g x r := by
  obtain ⟨x,hx⟩ := h.onto r
  let g i := if i = x then r else skip r (f (dropAt x i))
  have a : Pair f g x r := ⟨hx,by simp [g],by intro i;simp [g,skip_ne,drop_skip]⟩
  have hh := a.ups hr h
  exact ⟨g,⟨hh,(hh.failure hr a.newX).mpr a.next⟩,x,a⟩
lemma shrink (h : Bad l m w r g) (hr : r ≤ l) :
    ∃ f, Good l m w r f ∧ ∃ x, Pair f g x r := by
  obtain ⟨x,hx⟩ := h.1.onto r
  have hn := (h.1.failure hr hx).mp h.2
  let f i := dropAt r (g (skip x i))
  have a : Pair f g x r := by
    refine ⟨?_,hx,?_⟩
    · simp [f,skip,hn,dropAt]
    · intro i
      exact (skip_drop (show g (skip x i) ≠ r from fun e =>
        skip_ne _ _ (h.1.inj (e.trans hx.symm)))).symm
  exact ⟨f,a.down hr h.1,x,a⟩
noncomputable def bijection (l m w r : ℕ) (hr : r ≤ l) :
    {f // Good l m w r f} ≃ {g // Bad l m w r g} := by
  classical
  choose e he pe using fun f : {f // Good l m w r f} => extend f.property hr
  choose d hd pd using fun g : {g // Bad l m w r g} => shrink g.property hr
  refine ⟨fun f => ⟨e f,he f⟩,fun g => ⟨d g,hd g⟩,?_,?_⟩
  · intro f
    obtain ⟨x,hx⟩ := pe f
    obtain ⟨y,hy⟩ := pd ⟨e f,he f⟩
    have eq := (he f).1.inj (hx.newX.trans hy.newX.symm)
    subst y
    apply Subtype.ext
    funext i
    exact (skip_mono r).injective ((hy.rest i).symm.trans (hx.rest i))
  · intro g
    obtain ⟨x,hx⟩ := pd g
    obtain ⟨y,hy⟩ := pe ⟨d g,hd g⟩
    have eq := (hd g).inj (hx.atX.trans hy.atX.symm)
    subst y
    apply Subtype.ext
    funext i
    rcases split_index x i with rfl|⟨t,rfl⟩
    · exact hy.newX.trans hx.newX.symm
    · exact (hy.rest t).trans (hx.rest t).symm
def readP (p : Equiv.Perm (Fin n)) (i : ℕ) := if h : i < n then (p ⟨i,h⟩).val else i
lemma read_at (p : Equiv.Perm (Fin n)) (i : Fin n) : readP p i = (p i).val := by
  simp [readP]
lemma read_lt (p : Equiv.Perm (Fin n)) {i} (hi : i < n) : readP p i < n := by
  simp [readP,hi]
lemma read_inj (p : Equiv.Perm (Fin n)) : Function.Injective (readP p) := by
  intro i j he
  by_cases hi : i < n <;> by_cases hj : j < n
  · simp only [readP,dif_pos hi,dif_pos hj] at he
    exact congrArg Fin.val (p.injective (Fin.ext he))
  · rw [show readP p j = j by simp [readP,hj]] at he
    have := read_lt p hi
    omega
  · rw [show readP p i = i by simp [readP,hi]] at he
    have := read_lt p hj
    omega
  · simpa [readP,hi,hj] using he
lemma read_surj (p : Equiv.Perm (Fin n)) : Function.Surjective (readP p) := by
  intro i
  by_cases hi : i < n
  · exact ⟨(p.symm ⟨i,hi⟩).val,by rw [read_at,p.apply_symm_apply]⟩
  exact ⟨i,by simp [readP,hi]⟩
lemma read_avoid (p : Equiv.Perm (Fin n)) (b : Fin k → ℕ) :
    Avoid n (readP p) b ↔ AvoidsPattern p b := by
  constructor
  · intro h
    rintro ⟨a,ha⟩
    apply h
    refine ⟨fun i => (a i).val,fun i j e => a.strictMono e,fun i => (a i).isLt,?_⟩
    intro i j
    rw [read_at, read_at]
    exact ha i j
  · intro h
    rintro ⟨a,hm,hb,he⟩
    apply h
    let t : Fin k ↪o Fin n := OrderEmbedding.ofStrictMono (fun i => ⟨a i,hb i⟩)
      (fun _ _ hij => hm hij)
    refine ⟨t,?_⟩
    intro i j
    have hh := he i j
    simp only [readP,dif_pos (hb i),dif_pos (hb j)] at hh
    exact hh
noncomputable def model (l m w r : ℕ) :
    {p : Equiv.Perm (Fin (l+1+m)) // Good l m w r (readP p)} ≃ {f // Good l m w r f} := by
  let F : {p : Equiv.Perm (Fin (l+1+m)) // Good l m w r (readP p)} → {f // Good l m w r f} :=
    fun p => ⟨readP p.val,p.property⟩
  apply Equiv.ofBijective F
  constructor
  · intro p q he
    apply Subtype.ext
    ext i
    have hh : readP p.val i = readP q.val i := congrFun (congrArg Subtype.val he) i
    simpa only [read_at] using hh
  · rintro ⟨f,h⟩
    let t (i : Fin (l+1+m)) : Fin (l+1+m) := ⟨f i,h.bound i i.isLt⟩
    have hi : Function.Injective t := fun _ _ e => Fin.ext (h.inj (congrArg Fin.val e))
    let p := Equiv.ofBijective t (Finite.injective_iff_bijective.mp hi)
    have eq : readP p = f := by
      funext i
      by_cases hn : i < l+1+m
      · rw [readP,dif_pos hn];rfl
      rw [readP,dif_neg hn,h.tail i (by omega)]
    exact ⟨⟨p,by rw [eq];exact h⟩,Subtype.ext eq⟩
instance finite_good : Finite {f // Good l m w r f} :=
  Finite.of_surjective _ (model l m w r).surjective
instance finite_bad : Finite {f // Bad l m w r f} :=
  Finite.of_injective (fun f : {f // Bad l m w r f} =>
    (⟨f.val,f.property.1⟩ : {f // Good (l+1) m w r f})) (fun _ _ e =>
      Subtype.ext (congrArg (fun g : {g // Good (l+1) m w r g} => g.val) e))
noncomputable def count (l m w r : ℕ) : ℤ := Nat.card {f // Good l m w r f}
lemma pascal (hr : r ≤ l) :
    count (l+1) m w r = count (l+1) m w (r+1) + count l m w r := by
  classical
  let T := {g // Good (l+1) m w r g}
  let P : T → Prop := fun g => Good (l+1) m w (r+1) g.val
  let e : {g // Good (l+1) m w (r+1) g} ≃ {g : T // P g} :=
    ⟨fun g => ⟨⟨g.val,g.property.weaken⟩,g.property⟩,fun g => ⟨g.val.val,g.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  let d : {g // Bad l m w r g} ≃ {g : T // ¬ P g} :=
    ⟨fun g => ⟨⟨g.val,g.property.1⟩,g.property.2⟩,fun g => ⟨g.val.val,g.val.property,g.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  have : Finite {g : T // P g} := Finite.of_surjective _ e.surjective
  have : Finite {g : T // ¬ P g} := Finite.of_surjective _ d.surjective
  unfold count
  rw [Nat.card_congr e,Nat.card_congr ((bijection l m w r hr).trans d),← Nat.cast_add,
    ← Nat.card_sum,Nat.card_congr (Equiv.sumCompl P)]
lemma expand (l m w r : ℕ) :
    count (r+l) m w r =
      ∑ k ∈ Finset.range (l+1), (l.choose k : ℤ) * count (r+k) m w (r+k) := by
  induction l generalizing r with
  | zero => simp
  | succ l ih =>
    rw [← Nat.add_assoc,pascal (by omega)]
    rw [show r+l+1 = (r+1)+l by omega,ih (r+1),ih r]
    rw [Finset.sum_range_succ' (n := l+1) (f := fun k =>
      ((l+1).choose k : ℤ) * count (r+k) m w (r+k))]
    simp only [Nat.choose_succ_succ,Nat.cast_add,add_mul,Finset.sum_add_distrib,
      Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.add_zero]
    rw [Finset.sum_range_succ' (n := l) (f := fun k =>
      (l.choose k : ℤ) * count (r+k) m w (r+k))]
    have H : ∀ k, r+1+k = r+(k+1) := by intro k;omega
    simp only [H,Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.add_zero]
    rw [Finset.sum_range_succ (n := l) (f := fun k =>
      (l.choose (k+1) : ℤ) * count (r+(k+1)) m w (r+(k+1)))]
    simp only [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self l),Nat.cast_zero,zero_mul]
    ring
variable {p : Equiv.Perm (Fin (l+1+m))}
lemma assemble
    (a : AvoidsPattern p ![2,1,4,3]) (b : AvoidsPattern p ![4,1,5,2,6,3])
    (hl : ∀ i, i.val = l+m → (p i).val = l)
    (ho : ∀ i j, i < j → (p i).val < l → (p j).val < l → p i < p j)
    (hf : l < readP p 0) (hg : ∀ i, readP p i < r → l < readP p (i+1))
    (hw : w ≤ l+1+m) (hi : ∀ i j, i < j → j.val < w → p i < p j) :
    Good l m w r (readP p) := by
  have hend : readP p (l+m) = l := by
    simpa [readP,show l+m < l+1+m by omega] using hl ⟨l+m,by omega⟩ rfl
  refine ⟨fun _ h => read_lt p h,read_inj p,read_surj p,
    fun _ h => by simp [readP,not_lt.mpr h],(read_avoid _ _).mpr a,(read_avoid _ _).mpr b,
    hend,?_,hf,hg,hw,?_⟩
  · intro i j hij h1 h2
    have hj : j < l+1+m := by
      by_contra hn
      simp only [readP,dif_neg hn] at h2
      omega
    have e : readP p i < l := by
      by_contra hh
      have := read_inj p (show readP p i = readP p (l+m) by omega)
      omega
    by_cases hj' : readP p j < l
    · have hi' : i < l+1+m := by omega
      simp only [readP,dif_pos hj,dif_pos hi'] at hj' e ⊢
      exact ho ⟨i,hi'⟩ ⟨j,hj⟩ hij e hj'
    omega
  · intro i j hij hj
    have hi' : i < l+1+m := by omega
    have hj' : j < l+1+m := by omega
    simp only [readP,dif_pos hi',dif_pos hj']
    exact hi ⟨i,hi'⟩ ⟨j,hj'⟩ hij hj
lemma first_u (hm : 1 ≤ m)
    (hl : ∀ i, i.val = l+m → (p i).val = l)
    (ho : ∀ i j, i < j → (p i).val < l → (p j).val < l → p i < p j)
    (hf : 0 < l → ∀ i, i.val = 0 → (p i).val ≠ 0) :
    l < readP p 0 := by
  let z : Fin (l+1+m) := ⟨0,by omega⟩
  have hz : (p z).val ≠ l := by
    intro e
    have hh := p.injective (Fin.ext (e.trans (hl ⟨l+m,by omega⟩ rfl).symm))
    have : (0 : ℕ) = l+m := congrArg Fin.val hh
    omega
  change l < readP p z.val
  rw [read_at]
  by_contra! hh
  have hl' : 0 < l := by omega
  have hn := hf hl' z rfl
  obtain ⟨i,hi⟩ := p.surjective z
  have hi' : (p i).val = 0 := congrArg Fin.val hi
  have he : i ≠ z := by intro e;subst i;omega
  have ht := ho z i (by change 0 < i.val;exact Nat.pos_of_ne_zero (fun e => he (Fin.ext e))) (by omega) (by omega)
  omega
lemma first_e (hm : 1 ≤ m)
    (hl : ∀ i, i.val = l+m → (p i).val = l)
    (hf : ∀ i, i.val = 0 → l ≤ (p i).val) :
    l < readP p 0 := by
  let z : Fin (l+1+m) := ⟨0,by omega⟩
  change l < readP p z.val
  rw [read_at]
  have h := hf z rfl
  by_contra! hh
  have he := p.injective (Fin.ext ((le_antisymm hh h).trans (hl ⟨l+m,by omega⟩ rfl).symm))
  have : (0 : ℕ) = l+m := congrArg Fin.val he
  omega
lemma gap_e
    (hl : ∀ i, i.val = l+m → (p i).val = l)
    (hg : ∀ i j, j.val = i.val+1 → (p i).val < l → l ≤ (p j).val)
    (he : ∀ i, i.val+2 = l+1+m → l ≤ (p i).val) :
    ∀ i, readP p i < l → l < readP p (i+1) := by
  intro i hi
  by_cases h : i < l+1+m
  · rw [readP,dif_pos h] at hi
    by_cases h' : i+1 < l+1+m
    · rw [readP,dif_pos h']
      have hj := hg ⟨i,h⟩ ⟨i+1,h'⟩ rfl hi
      by_contra! hn
      have hh := p.injective (Fin.ext ((le_antisymm hn hj).trans (hl ⟨l+m,by omega⟩ rfl).symm))
      have : i+1 = l+m := congrArg Fin.val hh
      exact (not_le.mpr hi) (he _ (by simp;omega))
    rw [readP,dif_neg h'];omega
  rw [readP,dif_neg h] at hi;omega
lemma Good.endP (h : Good l m w r (readP p)) (i : Fin (l+1+m)) (he : i.val = l+m) :
    (p i).val = l := by rw [← read_at,he,h.last]
lemma Good.orderP (h : Good l m w r (readP p)) (i j : Fin (l+1+m))
    (hij : i < j) (hi : (p i).val < l) (hj : (p j).val < l) : p i < p j := by
  rw [← read_at] at hi hj
  have := h.lows _ _ (show i.val < j.val from hij) hi.le hj.le
  rw [read_at,read_at] at this
  exact this
lemma Good.incP (h : Good l m w r (readP p)) (i j : Fin (l+1+m))
    (hij : i < j) (hj : j.val < w) : p i < p j := by
  have := h.inc _ _ (show i.val < j.val from hij) hj
  rw [read_at,read_at] at this
  exact this
end LowRuns
open LowRuns
theorem sub_H1 : OMA.R_oeis_a022558_R1_H2_R1_H3_R1.H1 := by
  intro u E hu hE l m w hm
  have cu : u l m w = count l m w 0 := by
    rw [hu,count,← Nat.card_congr (model l m w 0)]
    congr 2
    apply congrArg Subtype
    funext p
    apply propext
    constructor
    · rintro ⟨a,b,c,d,e,h,i⟩
      exact assemble a b c d (first_u hm c d e) (by intro j hj;omega) h i
    · intro h
      refine ⟨(read_avoid _ _).mp h.a4,(read_avoid _ _).mp h.a6,h.endP,h.orderP,?_,
        h.width,h.incP⟩
      intro _ i hi
      rw [← read_at,hi]
      have := h.first
      omega
  have ce (k) : E k m w = count k m w k := by
    rw [hE,count,← Nat.card_congr (model k m w k)]
    congr 2
    apply congrArg Subtype
    funext p
    apply propext
    constructor
    · rintro ⟨a,b,c,d,e,h,i,j,t⟩
      exact assemble a b c d (first_e hm c h) (gap_e c e i) j t
    · intro h
      refine ⟨(read_avoid _ _).mp h.a4,(read_avoid _ _).mp h.a6,h.endP,h.orderP,?_,?_,?_,
        h.width,h.incP⟩
      · intro i j hij hi
        rw [← read_at] at hi
        rw [← read_at,hij]
        exact (h.gap _ hi).le
      · intro i hi
        rw [← read_at,hi]
        exact h.first.le
      · intro i hi
        rw [← read_at]
        by_contra! he
        have ht := h.gap _ he
        rw [show i.val + 1 = k+m by omega,h.last] at ht
        omega
  simpa only [cu,ce,Nat.zero_add] using (expand l m w 0)
end
section
namespace SkewGluing
open OMA.S_oeis_a022558 (AvoidsPattern)
variable {n : ℕ} {p : Fin n → ℕ} {S D : Fin n → Prop}
structure Clean (p : Fin n → ℕ) (S : Fin n → Prop) : Prop where
  four : ∀ a b c d, a < b → b < c → c < d →
    p b < p a → p a < p d → p d < p c → S a → S b → S c → S d → False
  six : ∀ a b c d e f, a < b → b < c → c < d → d < e → e < f →
    p b < p d → p d < p f → p f < p a → p a < p c → p c < p e →
    S a → S b → S c → S d → S e → S f → False
lemma Clean.restrict (h : Clean p S) (sub : ∀ i, D i → S i) : Clean p D where
  four a b c d ab bc cd ba ad dc A B C D' :=
    h.four a b c d ab bc cd ba ad dc (sub _ A) (sub _ B) (sub _ C) (sub _ D')
  six a b c d e f ab bc cd de ef bd df fa ac ce A B C D' E F :=
    h.six a b c d e f ab bc cd de ef bd df fa ac ce
      (sub _ A) (sub _ B) (sub _ C) (sub _ D') (sub _ E) (sub _ F)
abbrev Whole (p : Fin n → ℕ) := Clean p (fun _ => True)
abbrev values (q : Equiv.Perm (Fin n)) (i : Fin n) : ℕ := (q i).val
set_option maxHeartbeats 1600000 in
theorem official (q : Equiv.Perm (Fin n)) :
    (AvoidsPattern q ![2,1,4,3] ∧ AvoidsPattern q ![4,1,5,2,6,3]) ↔ Whole (values q) := by
  constructor
  · rintro ⟨h4,h6⟩
    constructor
    · intro a b c d ab bc cd ba ad dc _ _ _ _
      let g : Fin 4 → Fin n := ![a,b,c,d]
      have hm : StrictMono g := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [g, Fin.lt_def, -Fin.val_fin_lt] at hij ⊢ <;> omega
      apply h4
      refine ⟨OrderEmbedding.ofStrictMono g hm, fun i j => ?_⟩
      unfold values at ba ad dc
      fin_cases i <;> fin_cases j <;>
        simp [g, Fin.lt_def, OrderEmbedding.ofStrictMono, -Fin.val_fin_lt] <;> omega
    · intro a b c d e f ab bc cd de ef bd df fa ac ce _ _ _ _ _ _
      let g : Fin 6 → Fin n := ![a,b,c,d,e,f]
      have hm : StrictMono g := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [g, Fin.lt_def, -Fin.val_fin_lt] at hij ⊢ <;> omega
      apply h6
      refine ⟨OrderEmbedding.ofStrictMono g hm, fun i j => ?_⟩
      unfold values at bd df fa ac ce
      fin_cases i <;> fin_cases j <;>
        simp [g, Fin.lt_def, OrderEmbedding.ofStrictMono, -Fin.val_fin_lt] <;> omega
  · intro h
    constructor
    · rintro ⟨g,H⟩
      exact h.four (g 0) (g 1) (g 2) (g 3)
        (g.strictMono (by decide)) (g.strictMono (by decide)) (g.strictMono (by decide))
        ((H 1 0).mpr (by decide)) ((H 0 3).mpr (by decide)) ((H 3 2).mpr (by decide))
        trivial trivial trivial trivial
    · rintro ⟨g,H⟩
      exact h.six (g 0) (g 1) (g 2) (g 3) (g 4) (g 5)
        (g.strictMono (by decide)) (g.strictMono (by decide)) (g.strictMono (by decide))
        (g.strictMono (by decide)) (g.strictMono (by decide))
        ((H 1 3).mpr (by decide)) ((H 3 5).mpr (by decide)) ((H 5 0).mpr (by decide))
        ((H 0 2).mpr (by decide)) ((H 2 4).mpr (by decide))
        trivial trivial trivial trivial trivial trivial
def Rising (p : Fin n → ℕ) (S : Fin n → Prop) (t : ℕ) : Prop :=
  ∀ i j, S i → S j → i < j → t < p i → t < p j → p i < p j
def Separated (p : Fin n → ℕ) (S : Fin n → Prop) (t : ℕ) : Prop :=
  ∀ i j k l, S i → S j → S k → S l → i < j → j < k → k < l →
    t < p i → p j ≤ t → t < p k → p l ≤ t → p l < p j
def Thin (p : Fin n → ℕ) (S : Fin n → Prop) (t : ℕ) (i : Fin n) : Prop :=
  S i ∧ (p i ≤ t ∨ ∀ j, S j → j < i → p j ≤ t)
variable {t : ℕ}
private lemma replacePeak (inc : Rising p S t) (sep : Separated p S t)
    {b c d : Fin n} (B : S b) (C : S c) (D' : S d)
    (bc : b < c) (cd : c < d) (bd : p b < p d) (dc : p d < p c) (hc : t < p c) :
    p d ≤ t ∧ (∀ i, S i → i ≤ b → p i ≤ t) ∧
      ∃ k, b < k ∧ k < d ∧ t < p k ∧ Thin p S t k := by
  classical
  have nd : p d ≤ t := by
    by_contra h
    exact (not_lt.mpr dc.le) (inc c d C D' cd hc (by omega))
  have small : ∀ i, S i → i ≤ b → p i ≤ t := by
    intro i I ib
    by_contra hi
    have ib' : i < b := lt_of_le_of_ne ib (by intro e; subst i; omega)
    have := sep i b c d I B C D' ib' bc cd (by omega) (by omega) hc nd
    omega
  let U := Finset.univ.filter (fun i => S i ∧ t < p i)
  have mc : c ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, C, hc⟩
  let k := U.min' ⟨c, mc⟩
  obtain ⟨_, K, hk⟩ := Finset.mem_filter.mp (show k ∈ U from Finset.min'_mem U _)
  have kc : k ≤ c := Finset.min'_le U c mc
  have bk : b < k := lt_of_not_ge fun h => (not_lt.mpr (small k K h)) hk
  refine ⟨nd, small, k, bk, lt_of_le_of_lt kc cd, hk, K, Or.inr ?_⟩
  intro j J jk
  by_contra hj
  have mj : j ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, J, by omega⟩
  exact not_lt.mpr (show k ≤ j from Finset.min'_le U j mj) jk
theorem collapse (inc : Rising p S t) (sep : Separated p S t) :
    Clean p S ↔ Clean p (Thin p S t) := by
  refine ⟨fun h => h.restrict fun _ hi => hi.1, ?_⟩
  intro h
  constructor
  · intro a b c d ab bc cd ba ad dc A B C D'
    by_cases hc : t < p c
    · obtain ⟨nd,sm,k,bk,kd,hk,K⟩ := replacePeak inc sep B C D' bc cd (by omega) dc hc
      exact h.four a b k d ab bk kd ba ad (by omega)
        ⟨A, Or.inl (by omega)⟩ ⟨B, Or.inl (by omega)⟩ K ⟨D', Or.inl nd⟩
    · exact h.four a b c d ab bc cd ba ad dc
        ⟨A, Or.inl (by omega)⟩ ⟨B, Or.inl (by omega)⟩
        ⟨C, Or.inl (by omega)⟩ ⟨D', Or.inl (by omega)⟩
  · intro a b c d e f ab bc cd de ef bd df fa ac ce A B C D' E F
    by_cases he : t < p e
    · obtain ⟨nf,sm,k,dk,kf,hk,K⟩ := replacePeak inc sep D' E F de ef df (by omega) he
      have nc := sm c C cd.le
      exact h.six a b c d k f ab bc cd dk kf bd df fa ac (by omega)
        ⟨A, Or.inl (by omega)⟩ ⟨B, Or.inl (by omega)⟩ ⟨C, Or.inl nc⟩
        ⟨D', Or.inl (by omega)⟩ K ⟨F, Or.inl nf⟩
    · exact h.six a b c d e f ab bc cd de ef bd df fa ac ce
        ⟨A, Or.inl (by omega)⟩ ⟨B, Or.inl (by omega)⟩ ⟨C, Or.inl (by omega)⟩
        ⟨D', Or.inl (by omega)⟩ ⟨E, Or.inl (by omega)⟩ ⟨F, Or.inl (by omega)⟩
structure Frame (p : Fin n → ℕ) (h s z : Fin n) : Prop where
  inj : Function.Injective p
  last : ∀ i, i ≤ z
  hs : h < s
  sz : s < z
  low : p s < p z
  high : p z < p h
  first : ∀ i, i ≤ s → p z < p i → p h ≤ p i
  ordered : ∀ i j, i < j → p i ≤ p z → p j ≤ p z → p i < p j
variable {h s z : Fin n}
def Tail (s : Fin n) (i : Fin n) := s < i
def Skeleton (p : Fin n → ℕ) (h s z : Fin n) (i : Fin n) :=
  i ≤ s ∨ p h < p i ∨ i = z
lemma Frame.after (u : Frame p h s z) {i : Fin n} (si : s < i) : p s < p i := by
  by_cases hi : p i ≤ p z
  · exact u.ordered s i si u.low.le hi
  · exact lt_trans u.low (lt_of_not_ge hi)
lemma Frame.desc (u : Frame p h s z) {a b : Fin n} (as' : a ≤ s)
    (ab : a < b) (ba : p b < p a) : a < s ∧ p h ≤ p a := by
  have az : p z < p a := by
    by_contra ha
    have := u.ordered a b ab (by omega) (by omega)
    omega
  have := u.low
  exact ⟨lt_of_le_of_ne as' (by intro e; subst a; omega), u.first _ as' az⟩
lemma Frame.rising (u : Frame p h s z) (clean : Clean p (Skeleton p h s z)) :
    Rising p (Tail s) (p h) := by
  intro i j si _ ij hi hj
  have ne : p i ≠ p j := u.inj.ne ij.ne
  have sh := lt_trans u.low u.high
  by_contra bad
  exact clean.four h s i j u.hs si ij sh hj (by omega)
    (.inl u.hs.le) (.inl le_rfl) (.inr (.inl hi)) (.inr (.inl hj))
lemma Frame.separated (u : Frame p h s z) (clean : Whole p) :
    Separated p (Tail s) (p h) := by
  intro i j k l si sj sk sl ij jk kl hi nj hk nl
  have ne : p j ≠ p l := u.inj.ne (lt_trans jk kl).ne
  have ne' : p h ≠ p l := u.inj.ne (lt_trans u.hs sl).ne
  have ik := u.rising (clean.restrict (D := Skeleton p h s z) (fun _ _ => trivial))
    i k si sk (lt_trans ij jk) hi hk
  by_contra bad
  exact clean.six h s i j k l u.hs si ij jk kl (u.after sj)
    (by omega) (by omega) hi ik trivial trivial trivial trivial trivial trivial
private lemma unmarked (inc : Rising p (Tail s) t) {i j : Fin n}
    (si : s < i) (ij : i < j) (ji : p j < p i) : p j ≤ t := by
  by_contra hj
  exact (not_lt.mpr ji.le) (inc i j si (lt_trans si ij) ij (by omega) (by omega))
private theorem join (u : Frame p h s z) (sk : Clean p (Skeleton p h s z))
    (ta : Clean p (Tail s)) (sep : Separated p (Tail s) (p h)) : Whole p := by
  have inc := u.rising sk
  have pre : ∀ i, i ≤ s → Skeleton p h s z i := fun _ v => .inl v
  have marked : ∀ i, p h < p i → Skeleton p h s z i := fun _ v => .inr (.inl v)
  have endZ : Skeleton p h s z z := .inr (.inr rfl)
  constructor
  · intro a b c d ab bc cd ba ad dc _ _ _ _
    by_cases sa : s < a
    · exact ta.four a b c d ab bc cd ba ad dc sa (by unfold Tail; omega)
        (by unfold Tail; omega) (by unfold Tail; omega)
    obtain ⟨as',ha⟩ := u.desc (le_of_not_gt sa) ab ba
    have hd := lt_of_le_of_lt ha ad
    have cs : c ≤ s := le_of_not_gt fun sc => not_lt.mpr (unmarked inc sc cd dc) hd
    exact sk.four a b c d ab bc cd ba ad dc (pre _ as'.le) (pre _ (by omega))
      (pre _ cs) (marked _ hd)
  · intro a b c d e f ab bc cd de ef bd df fa ac ce _ _ _ _ _ _
    by_cases sa : s < a
    · exact ta.six a b c d e f ab bc cd de ef bd df fa ac ce sa
        (by unfold Tail; omega) (by unfold Tail; omega) (by unfold Tail; omega)
        (by unfold Tail; omega) (by unfold Tail; omega)
    obtain ⟨as',ha⟩ := u.desc (le_of_not_gt sa) ab (by omega)
    have hc := lt_of_le_of_lt ha ac
    have he := lt_trans hc ce
    have A := pre _ as'.le
    have C := marked _ hc
    have E := marked _ he
    by_cases sc : s < c
    · have se := lt_trans sc (lt_trans cd de)
      have nd := unmarked inc sc cd (by omega)
      have nf := unmarked inc se ef (by omega)
      have := sep c d e f sc (lt_trans sc cd) se (lt_trans se ef)
        cd de ef hc nd he nf
      omega
    have cs : c < s := lt_of_le_of_ne (le_of_not_gt sc)
      (by intro eq; subst c; have := u.low; have := u.high; omega)
    have B := pre b (by omega)
    by_cases hf : p h < p f
    · have es : e ≤ s := le_of_not_gt fun se =>
        not_lt.mpr (unmarked inc se ef (by omega)) hf
      exact sk.six a b c d e f ab bc cd de ef bd df fa ac ce A B C
        (pre _ (by omega)) E (marked _ hf)
    have ez := lt_of_lt_of_le ef (u.last f)
    have za := lt_of_lt_of_le u.high ha
    by_cases sd : s < d
    · have bz : p b ≤ p z := by
        by_contra h'
        have := u.first b (by omega) (by omega)
        omega
      have bs' := u.ordered b s (by omega) bz u.low.le
      exact sk.six a b c s e z ab bc cs (lt_trans sd de) ez
        bs' u.low za ac ce A B C (pre _ le_rfl) E endZ
    · have dz : p d ≤ p z := by
        by_contra h'
        have := u.first d (le_of_not_gt sd) (by omega)
        omega
      have dz' := u.ordered d z (lt_trans de ez) dz le_rfl
      exact sk.six a b c d e z ab bc cd de ez bd dz' za ac ce A B C
        (pre _ (le_of_not_gt sd)) E endZ
theorem prefixCut (u : Frame p h s z) :
    Whole p ↔ Clean p (Skeleton p h s z) ∧ Separated p (Tail s) (p h) ∧
      Clean p (Thin p (Tail s) (p h)) := by
  constructor
  · intro good
    exact ⟨good.restrict fun _ _ => trivial, u.separated good, good.restrict fun _ _ => trivial⟩
  · rintro ⟨sk,sep,sm⟩
    exact join u sk ((collapse (u.rising sk) sep).mpr sm) sep
theorem noStraddle (u : Frame p h s z) (sep : Separated p (Tail s) (p h))
    {i j k : Fin n} (si : s < i) (ij : i < j) (jk : j < k)
    (hi : p h < p i) (hk : p h < p k) : p z < p j := by
  have zh := u.high
  have kz : k < z := lt_of_le_of_ne (u.last k) (by intro h'; subst k; omega)
  by_contra small
  exact small (sep i j k z si (lt_trans si ij) (lt_trans si (lt_trans ij jk)) u.sz
    ij jk kz hi (by omega) hk zh.le)
theorem dropTerminal (endZ : ∀ i, i ≤ z)
    (one : ∀ a b, S a → S b → a < b → p a < p z → p b < p z → False) :
    Clean p S ↔ Clean p (fun i => S i ∧ i < z) := by
  refine ⟨fun h' => h'.restrict fun _ hi => hi.1, ?_⟩
  intro ok
  constructor
  · intro a b c d ab bc cd ba ad dc A B C D'
    rcases (endZ d).eq_or_lt with rfl | dz
    · exact one a b A B ab ad (lt_trans ba ad)
    exact ok.four a b c d ab bc cd ba ad dc ⟨A, by omega⟩ ⟨B, by omega⟩ ⟨C, by omega⟩ ⟨D', dz⟩
  · intro a b c d e f ab bc cd de ef bd df fa ac ce A B C D' E F
    rcases (endZ f).eq_or_lt with rfl | fz
    · exact one b d B D' (lt_trans bc cd) (lt_trans bd df) df
    exact ok.six a b c d e f ab bc cd de ef bd df fa ac ce
      ⟨A, by omega⟩ ⟨B, by omega⟩ ⟨C, by omega⟩ ⟨D', by omega⟩ ⟨E, by omega⟩ ⟨F, fz⟩
theorem separatedCut (q : Equiv.Perm (Fin n)) (u : Frame (values q) h s z)
    (one : ∀ a b, s < a → a < b → q a < q z → q b < q z → False) :
    (AvoidsPattern q ![2,1,4,3] ∧ AvoidsPattern q ![4,1,5,2,6,3]) ↔
    Clean (values q) (Skeleton (values q) h s z) ∧
    Separated (values q) (Tail s) (values q h) ∧
    Clean (values q) (fun i => Thin (values q) (Tail s) (values q h) i ∧ i < z) := by
  rw [official, prefixCut u, dropTerminal (S := Thin (values q) (Tail s) (values q h))
    u.last (fun a b A _ ab az bz => one a b A.1 ab az bz)]
def Core (p : Fin n → ℕ) (h s : Fin n) (i : Fin n) := i < s ∨ p h < p i
theorem firstLow (u : Frame p h s z) (first : ∀ i, i < s → p z < p i) :
    Whole p ↔ Clean p (Core p h s) ∧ Rising p (Tail s) (p h) ∧
      Separated p (Tail s) (p h) ∧ Clean p (Thin p (Tail s) (p h)) := by
  rw [prefixCut u]
  refine ⟨fun ⟨sk,sep,sm⟩ =>
    ⟨sk.restrict (fun _ hi => hi.elim (fun v => .inl v.le) (fun v => .inr (.inl v))),
      u.rising sk, sep, sm⟩, ?_⟩
  rintro ⟨co,inc,sep,sm⟩
  refine ⟨?_,sep,sm⟩
  have zh := u.high
  have ls := u.low
  have sz := u.sz
  have only : ∀ i, Skeleton p h s z i → p i < p z → i = s := by
    intro i hi iz
    rcases hi with hi|hi|rfl
    · exact hi.eq_or_lt.resolve_right (fun v => not_lt.mpr iz.le (first _ v))
    · omega
    · omega
  have sn : ∀ i, Skeleton p h s z i → i < z → ¬ i < s → i = s ∨ p h < p i := by
    intro i hi iz is'
    rcases hi with hi|hi|hi <;> omega
  apply (dropTerminal u.last (fun a b A B ab az bz =>
    ab.ne ((only a A az).trans (only b B bz).symm))).mpr
  have pair : ∀ a b, (Skeleton p h s z a ∧ a < z) → (Skeleton p h s z b ∧ b < z) →
      a < b → p b < p a → a < s := by
    intro a b A B ab ba
    by_contra ha
    obtain ha|ha := sn _ A.1 A.2 ha
    · subst a
      exact not_lt.mpr ba.le (u.after ab)
    obtain hb|hb := sn _ B.1 B.2 (by omega)
    · have := first a (by omega)
      omega
    have sa : s < a := by
      rcases lt_trichotomy a s with v|v|v
      · exact False.elim ((not_lt.mpr (show s ≤ a from by omega)) v)
      · subst a; omega
      · exact v
    exact not_lt.mpr ba.le (inc a b sa (lt_trans sa ab) ab ha hb)
  constructor
  · intro a b c d ab bc cd ba ad dc A B C D'
    have cs := pair c d C D' cd dc
    have za := first a (by omega)
    have ha := u.first a (by omega) za
    exact co.four a b c d ab bc cd ba ad dc (.inl (by omega)) (.inl (by omega))
      (.inl cs) (.inr (by omega))
  · intro a b c d e f ab bc cd de ef bd df fa ac ce A B C D' E F
    have es := pair e f E F ef (by omega)
    have zd := first d (by omega)
    have hd := u.first d (by omega) zd
    exact co.six a b c d e f ab bc cd de ef bd df fa ac ce
      (.inl (by omega)) (.inl (by omega)) (.inl (by omega))
      (.inl (by omega)) (.inl es) (.inr (by omega))
structure Block (p : Fin n → ℕ) (m w v : Fin n) : Prop where
  inj : Function.Injective p
  mw : m < w
  wv : w ≤ v
  bound : ∀ i, w ≤ i → p i ≤ p v
  gap : ∀ i, m ≤ i → i < w → p v < p i
def OrderedBelow (p : Fin n → ℕ) (w v : Fin n) : Prop :=
  ∀ i j, i < j → j < w → p i ≤ p v → p j ≤ p v → p i < p j
variable {m w v : Fin n}
theorem lastBlock (u : Block p m w v) :
    Whole p ↔ OrderedBelow p w v ∧
      Clean p (fun i => i < w ∨ i = v) ∧ Clean p (fun i => p i ≤ p v) := by
  constructor
  · intro good
    refine ⟨?_, good.restrict fun _ _ => trivial, good.restrict fun _ _ => trivial⟩
    intro i j ij jw iv jv
    have jm : j < m := lt_of_not_ge fun mj => not_lt.mpr jv (u.gap _ mj jw)
    have iv' := lt_of_le_of_ne iv (u.inj.ne (lt_of_lt_of_le (lt_trans ij jw) u.wv).ne)
    have ine := u.inj.ne ij.ne
    by_contra ji
    exact good.four i j m v ij jm (lt_of_lt_of_le u.mw u.wv)
      (by omega) iv' (u.gap m le_rfl u.mw) trivial trivial trivial trivial
  rintro ⟨ord,hi,lo⟩
  have before : ∀ i, p v < p i → i < w :=
    fun i H => lt_of_not_ge fun wi => not_lt.mpr (u.bound i wi) H
  have after : ∀ a b, a < b → p b < p a → p a ≤ p v → w ≤ b := by
    intro a b ab ba av
    exact le_of_not_gt fun bw => not_lt.mpr ba.le (ord a b ab bw av (by omega))
  constructor
  · intro a b c d ab bc cd ba ad dc _ _ _ _
    by_cases av : p a ≤ p v
    · have wb := after a b ab ba av
      exact lo.four a b c d ab bc cd ba ad dc av (u.bound b wb)
        (u.bound c (by omega)) (u.bound d (by omega))
    · have dw := before d (by omega)
      exact hi.four a b c d ab bc cd ba ad dc
        (.inl (by omega)) (.inl (by omega)) (.inl (by omega)) (.inl dw)
  · intro a b c d e f ab bc cd de ef bd df fa ac ce _ _ _ _ _ _
    by_cases av : p a ≤ p v
    · have wb := after a b ab (by omega) av
      exact lo.six a b c d e f ab bc cd de ef bd df fa ac ce av
        (u.bound b wb) (u.bound c (by omega)) (u.bound d (by omega))
        (u.bound e (by omega)) (u.bound f (by omega))
    · by_cases fw : f < w
      · exact hi.six a b c d e f ab bc cd de ef bd df fa ac ce
          (.inl (by omega)) (.inl (by omega)) (.inl (by omega))
          (.inl (by omega)) (.inl (by omega)) (.inl fw)
      have fv := u.bound f (le_of_not_gt fw)
      have ew := before e (by omega)
      exact hi.six a b c d e v ab bc cd de (lt_of_lt_of_le ew u.wv)
        bd (by omega) (by omega) ac ce
        (.inl (by omega)) (.inl (by omega)) (.inl (by omega))
        (.inl (by omega)) (.inl ew) (.inr rfl)
end SkewGluing
namespace SkewGluing
open OMA.S_oeis_a022558 (AvoidsPattern)
variable {n m k : ℕ} {p : Equiv.Perm (Fin n)} {q : Equiv.Perm (Fin m)}
  {r : Equiv.Perm (Fin k)} {D : Fin n → Prop}
  {e : Fin m ↪o Fin n} {g : Fin k ↪o Fin m}
structure Selection (p : Equiv.Perm (Fin n)) (D : Fin n → Prop)
    (q : Equiv.Perm (Fin m)) (e : Fin m ↪o Fin n) : Prop where
  indices : ∀ i, D i ↔ ∃ j, e j = i
  rel : ∀ i j, q i < q j ↔ p (e i) < p (e j)
lemma Selection.mem (sel : Selection p D q e) (i) : D (e i) :=
  (sel.indices _).mpr ⟨i,rfl⟩
theorem standardize (p : Equiv.Perm (Fin n)) (I : Finset (Fin n)) :
    ∃ (q : Equiv.Perm (Fin I.card)) (e : Fin I.card ↪o Fin n),
      Selection p (fun i => i ∈ I) q e := by
  let e := I.orderEmbOfFin rfl
  let V := I.image p
  have size : V.card = I.card := Finset.card_image_of_injective _ p.injective
  let f : Fin I.card → V := fun i =>
    ⟨p (e i), Finset.mem_image.mpr ⟨e i, I.orderEmbOfFin_mem rfl i,rfl⟩⟩
  let rank := (V.orderIsoOfFin size).symm
  have inj : Function.Injective (fun i => rank (f i)) := by
    intro i j eq
    exact e.injective (p.injective (congrArg Subtype.val (rank.injective eq)))
  let q := Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,rfl⟩)
  refine ⟨q,e,?_,?_⟩
  · intro i
    change i ∈ (I : Set (Fin n)) ↔ i ∈ Set.range e
    rw [show Set.range e = (I : Set (Fin n)) from I.range_orderEmbOfFin rfl]
  · intro i j
    exact rank.lt_iff_lt (x := f i) (y := f j)
theorem uniquePattern {q' : Equiv.Perm (Fin m)} (sel : Selection p D q e)
    (sel' : Selection p D q' e) : q = q' := by
  have mono : StrictMono (fun x => q' (q.symm x)) := by
    intro i j ij
    apply (sel'.rel _ _).mpr
    apply (sel.rel _ _).mp
    simpa only [Equiv.apply_symm_apply] using ij
  have self := mono.eq_id
  apply Equiv.ext
  intro i
  have eq := congrFun self (q i)
  simpa only [Equiv.symm_apply_apply,id_eq] using eq.symm
theorem uniqueStandardization (I : Finset (Fin n)) {e' : Fin m ↪o Fin n}
    {q' : Equiv.Perm (Fin m)} (size : I.card = m)
    (sel : Selection p (fun i => i ∈ I) q e)
    (sel' : Selection p (fun i => i ∈ I) q' e') : e = e' ∧ q = q' := by
  have same : e = e' := (Finset.orderEmbOfFin_unique' size sel.mem).trans
    (Finset.orderEmbOfFin_unique' size sel'.mem).symm
  subst e'
  exact ⟨rfl,uniquePattern sel sel'⟩
theorem Selection.clean (sel : Selection p D q e) :
    (AvoidsPattern q ![2,1,4,3] ∧ AvoidsPattern q ![4,1,5,2,6,3]) ↔ Clean (values p) D := by
  rw [official]
  have rel : ∀ i j, values q i < values q j ↔ values p (e i) < values p (e j) :=
    fun i j => sel.rel i j
  constructor
  · intro h
    constructor
    · intro a b c d ab bc cd ba ad dc A B C D'
      obtain ⟨i,rfl⟩ := (sel.indices _).mp A
      obtain ⟨j,rfl⟩ := (sel.indices _).mp B
      obtain ⟨k,rfl⟩ := (sel.indices _).mp C
      obtain ⟨l,rfl⟩ := (sel.indices _).mp D'
      exact h.four i j k l (e.lt_iff_lt.mp ab) (e.lt_iff_lt.mp bc) (e.lt_iff_lt.mp cd)
        ((rel _ _).mpr ba) ((rel _ _).mpr ad) ((rel _ _).mpr dc)
        trivial trivial trivial trivial
    · intro a b c d u v ab bc cd du uv bd dv va ac cu A B C D' U V
      obtain ⟨i,rfl⟩ := (sel.indices _).mp A
      obtain ⟨j,rfl⟩ := (sel.indices _).mp B
      obtain ⟨k,rfl⟩ := (sel.indices _).mp C
      obtain ⟨l,rfl⟩ := (sel.indices _).mp D'
      obtain ⟨o,rfl⟩ := (sel.indices _).mp U
      obtain ⟨t,rfl⟩ := (sel.indices _).mp V
      exact h.six i j k l o t (e.lt_iff_lt.mp ab) (e.lt_iff_lt.mp bc)
        (e.lt_iff_lt.mp cd) (e.lt_iff_lt.mp du) (e.lt_iff_lt.mp uv)
        ((rel _ _).mpr bd) ((rel _ _).mpr dv) ((rel _ _).mpr va)
        ((rel _ _).mpr ac) ((rel _ _).mpr cu) trivial trivial trivial trivial trivial trivial
  · intro h
    constructor
    · intro a b c d ab bc cd ba ad dc _ _ _ _
      exact h.four (e a) (e b) (e c) (e d) (e.strictMono ab) (e.strictMono bc)
        (e.strictMono cd) ((rel _ _).mp ba) ((rel _ _).mp ad) ((rel _ _).mp dc)
        (sel.mem _) (sel.mem _) (sel.mem _) (sel.mem _)
    · intro a b c d u v ab bc cd du uv bd dv va ac cu _ _ _ _ _ _
      exact h.six (e a) (e b) (e c) (e d) (e u) (e v) (e.strictMono ab)
        (e.strictMono bc) (e.strictMono cd) (e.strictMono du) (e.strictMono uv)
        ((rel _ _).mp bd) ((rel _ _).mp dv) ((rel _ _).mp va)
        ((rel _ _).mp ac) ((rel _ _).mp cu)
        (sel.mem _) (sel.mem _) (sel.mem _) (sel.mem _) (sel.mem _) (sel.mem _)
def Keep (p : Equiv.Perm (Fin n)) (s z i : Fin n) : Prop :=
  i ≤ s ∨ i = z ∨ ∃ a, a ≤ s ∧ p z < p a ∧ p a < p i
theorem keep_iff {h s z : Fin n} (u : Frame (values p) h s z) (i : Fin n) :
    Keep p s z i ↔ Skeleton (values p) h s z i := by
  constructor
  · rintro (is'|iz|⟨a,as',za,ai⟩)
    · exact .inl is'
    · exact .inr (.inr iz)
    · exact .inr (.inl (lt_of_le_of_lt (u.first a as' za) ai))
  · rintro (is'|hi|iz)
    · exact .inl is'
    · exact .inr (.inr ⟨h,u.hs.le,u.high,hi⟩)
    · exact .inr (.inl iz)
theorem nested {s t z i : Fin n} (st : s ≤ t) (hi : Keep p s z i) : Keep p t z i := by
  rcases hi with is'|iz|⟨a,as',za,ai⟩
  · exact .inl (is'.trans st)
  · exact .inr (.inl iz)
  · exact .inr (.inr ⟨a,as'.trans st,za,ai⟩)
theorem recover {s z : Fin m} {t : Fin n} (st : e s ≤ t)
    (sel : Selection p (Keep p t (e z)) q e) (i : Fin m) :
    Keep q s z i ↔ Keep p (e s) (e z) (e i) := by
  constructor
  · rintro (is'|iz|⟨a,as',za,ai⟩)
    · exact .inl (e.monotone is')
    · exact .inr (.inl (congrArg e iz))
    · exact .inr (.inr ⟨e a,e.monotone as',(sel.rel _ _).mp za,(sel.rel _ _).mp ai⟩)
  · rintro (is'|iz|⟨a,as',za,ai⟩)
    · exact .inl (e.le_iff_le.mp is')
    · exact .inr (.inl (e.injective iz))
    · obtain ⟨j,rfl⟩ := (sel.indices a).mp (.inl (as'.trans st))
      exact .inr (.inr ⟨j,e.le_iff_le.mp as',(sel.rel _ _).mpr za,(sel.rel _ _).mpr ai⟩)
theorem projectTwice {s z : Fin m} {t : Fin n} (st : e s ≤ t)
    (late : Selection p (Keep p t (e z)) q e)
    (early : Selection q (Keep q s z) r g) :
    Selection p (Keep p (e s) (e z)) r
      (OrderEmbedding.ofStrictMono (fun i => e (g i)) (e.strictMono.comp g.strictMono)) := by
  constructor
  · intro i
    change Keep p (e s) (e z) i ↔ ∃ j, e (g j) = i
    constructor
    · intro hi
      obtain ⟨a,rfl⟩ := (late.indices i).mp (nested st hi)
      obtain ⟨b,hb⟩ := (early.indices a).mp ((recover st late a).mpr hi)
      exact ⟨b,congrArg e hb⟩
    · rintro ⟨j,rfl⟩
      exact (recover st late _).mp (early.mem j)
  · exact fun i j => (early.rel i j).trans (late.rel _ _)
end SkewGluing
namespace SkewSlots
variable {n : ℕ}
abbrev Perm (n : ℕ) := Equiv.Perm (Fin (n+1))
abbrev top (q : Perm n) := q.symm (Fin.last n)
abbrev bot (q : Perm n) := q.symm 0
def IsCut (q : Perm n) (i : Fin (n+1)) : Prop :=
  top q < i ∧ ∀ u v, top q < u → u < i → i ≤ v → q v < q u
abbrev Cut (q : Perm n) := {i // IsCut q i}
abbrev Slot (q : Perm n) := Option (Cut q)
noncomputable def J (q : Perm n) := Nat.card (Cut q)
def pos (q : Perm n) : Slot q → ℕ
  | none => n+1
  | some i => i.val.val
def Legal (q : Perm n) (x : Slot q) : Prop :=
  top q < bot q → pos q x ≤ (bot q).val
abbrev Allowed (q : Perm n) := {x // Legal q x}
theorem cut_le_min (q : Perm n) (i : Cut q) (h : top q < bot q) :
    i.val ≤ bot q := by
  by_contra bad
  have rise := i.property.2 (bot q) i.val h (lt_of_not_ge bad) le_rfl
  simp only [bot, Equiv.apply_symm_apply] at rise
  exact not_lt.mpr (Fin.zero_le _) rise
theorem some_legal (q : Perm n) (i : Cut q) : Legal q (some i) :=
  fun h => cut_le_min q i h
theorem none_legal (q : Perm n) : Legal q none ↔ bot q ≤ top q := by
  constructor
  · intro h
    exact le_of_not_gt (fun t => not_le.mpr (bot q).isLt (h t))
  · intro h t
    exact False.elim (not_lt.mpr h t)
theorem slots (q : Perm n) : Nat.card (Slot q) = J q + 1 := Finite.card_option
theorem lostOne (q : Perm n) (h : top q < bot q) : Nat.card (Allowed q) = J q := by
  let f : Cut q → Allowed q := fun i => ⟨some i, some_legal _ i⟩
  have bij : Function.Bijective f := by
    constructor
    · intro i j e
      exact Option.some.inj (congrArg Subtype.val e)
    · rintro ⟨_|i, hi⟩
      · exact False.elim (not_lt.mpr ((none_legal q).mp hi) h)
      · exact ⟨i, rfl⟩
  exact Nat.card_congr (Equiv.ofBijective f bij).symm
theorem keptAll (q : Perm n) (h : bot q ≤ top q) : Nat.card (Allowed q) = J q + 1 := by
  have bij : Function.Bijective (fun i : Allowed q => i.val) :=
    ⟨Subtype.val_injective, fun x => ⟨⟨x, fun a => False.elim (not_lt.mpr h a)⟩, rfl⟩⟩
  exact (Nat.card_congr (Equiv.ofBijective _ bij)).trans (slots q)
theorem weakCuts (q : Perm n) (r : ℕ) :
    Nat.card (Sym (Slot q) r) = (J q + r).choose r := by
  rw [Sym.natCard_sym_eq_choose, slots, show J q + 1 + r - 1 = J q + r by omega]
theorem legalWeakCuts (q : Perm n) (r j : ℕ) (hj : Nat.card (Allowed q) = j+1) :
    Nat.card (Sym (Allowed q) r) = (j + r).choose r := by
  rw [Sym.natCard_sym_eq_choose, hj, show j + 1 + r - 1 = j + r by omega]
lemma coincident (q : Perm n) : top q = bot q ↔ n = 0 := by
  unfold top bot
  rw [q.symm.injective.eq_iff]
  constructor
  · intro e
    exact congrArg Fin.val e
  · intro e
    exact Fin.ext e
lemma zero_of_coincident (q : Perm n) (h : top q = bot q) : J q = 0 := by
  have hn := (coincident q).mp h
  have : IsEmpty (Cut q) := ⟨fun i => by
    have g := i.property.1
    have f := i.val.isLt
    omega⟩
  exact Finite.card_eq_zero_iff.mpr inferInstance
private lemma count_sum {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] :
    (Nat.card {a // P a} : ℤ) = ∑ a, if P a then (1 : ℤ) else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]
theorem distribution (C : Perm n → Prop) (j : ℕ) :
    (Nat.card {q : Perm n // C q ∧ 0 < n ∧ Nat.card (Allowed q) = j+1} : ℤ) =
    (Nat.card {q : Perm n // C q ∧ J q = j} : ℤ) -
    (Nat.card {q : Perm n // C q ∧ J q = j ∧ top q ≤ bot q} : ℤ) +
    (Nat.card {q : Perm n // C q ∧ J q = j+1 ∧ top q ≤ bot q} : ℤ) := by
  classical
  rw [count_sum, count_sum, count_sum, count_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rcases lt_trichotomy (top q) (bot q) with h | h | h
  · have hn : 0 < n := Nat.pos_of_ne_zero (mt (coincident q).mpr h.ne)
    rw [lostOne q h]
    simp [hn, h.le]
  · have hn := (coincident q).mp h
    have hj := zero_of_coincident q h
    have n0 : ¬ 0 < n := by omega
    simp [hj, h, n0]
  · have hn : 0 < n := Nat.pos_of_ne_zero (mt (coincident q).mpr h.ne')
    rw [keptAll q h.le]
    simp [hn, not_le.mpr h]
end SkewSlots
namespace SkewRecurrences
open PowerSeries
abbrev S := PowerSeries ℤ
def Step (w f : ℕ → S) (b : S) : Prop :=
  ∀ n : ℕ, ∃ e : S, b = (∑ i ∈ Finset.range (n+1), w i * f i) + X^(n+1) * e
lemma Step.scale {w f : ℕ → S} {b : S} (h : Step w f b) (y : S) :
    Step w (fun i => y * f i) (y * b) := by
  intro n
  obtain ⟨e,he⟩ := h n
  refine ⟨y*e, ?_⟩
  rw [he,mul_add,Finset.mul_sum,mul_left_comm y (X^(n+1))]
  exact congrArg (fun z => z + X^(n+1)*(y*e))
    (Finset.sum_congr rfl fun i _ => mul_left_comm y (w i) (f i))
lemma Step.coeff_eq {w f g : ℕ → S} {b c : S}
    (hb : Step w f b) (hc : Step w g c) (hz : ∀ i, coeff 0 (w i) = 0)
    (n : ℕ) (h : ∀ i k, k < n → coeff k (f i) = coeff k (g i)) :
    coeff n b = coeff n c := by
  obtain ⟨e,he⟩ := hb n
  obtain ⟨d,hd⟩ := hc n
  rw [he,hd,map_add,map_add,coeff_X_pow_mul',coeff_X_pow_mul',
    if_neg (Nat.not_succ_le_self n), if_neg (Nat.not_succ_le_self n),
    map_sum,map_sum,add_zero,add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_mul,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a (w i) * coeff b (f i)),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a (w i) * coeff b (g i))]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  by_cases h0 : k = 0
  · rw [h0,hz,zero_mul,zero_mul]
  · rw [h i (n-k) (by omega)]
variable (K : ℕ → ℕ → S) (T L : ℕ → S)
    (hz : ∀ i, coeff 0 (T i) = 0) (hl : ∀ i, coeff 0 (L i) = 0)
    (last : ∀ j, Step T (K j) (K (j+1) 0))
    (first : ∀ j l, Step L (fun t => K (j+t) l) (K j (l+1) - K j l))
include hz hl last first in
theorem geometric (Y : S) (hY : K 1 0 = Y * K 0 0) :
    ∀ j l, K (j+1) l = Y * K j l := by
  suffices h : ∀ n j l : ℕ, coeff n (K (j+1) l) = coeff n (Y * K j l) by
    intro j l
    exact PowerSeries.ext (fun n => h n j l)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro j l
    induction l with
    | zero =>
      cases j with
      | zero => rw [hY]
      | succ j =>
        exact (last (j+1)).coeff_eq ((last j).scale Y) hz n
          (fun i k hk => ih k hk j i)
    | succ l ihl =>
      have aux := (first (j+1) l).coeff_eq ((first j l).scale Y) hl n
        (fun i k hk => by
          rw [show j+1+i = j+i+1 by omega]
          exact ih k hk (j+i) l)
      rw [mul_sub,map_sub,map_sub,ihl] at aux
      exact sub_left_inj.mp aux
include first hl in
theorem vertical (Y Z : S) (hY : ∀ j l, K (j+1) l = Y * K j l)
    (hZ : K 0 1 = Z * K 0 0) : ∀ j l, K j (l+1) = Z * K j l := by
  have start : ∀ j, K j 1 = Z * K j 0 := by
    intro j
    induction j with
    | zero => exact hZ
    | succ j ih => rw [hY,hY j 0,ih,mul_left_comm Y]
  intro j l
  induction l generalizing j with
  | zero => exact start j
  | succ l ih =>
    have hs : K j (l+1+1) - K j (l+1) = Z * (K j (l+1) - K j l) := by
      apply PowerSeries.ext
      intro n
      apply (first j (l+1)).coeff_eq ((first j l).scale Z) hl n
      intro i k _
      rw [ih (j+i)]
    rw [mul_sub, ← ih j] at hs
    exact sub_left_inj.mp hs
end SkewRecurrences
namespace SkewRecurrences
open PowerSeries
lemma Step.unique {w f : ℕ → S} {b c : S} (hb : Step w f b) (hc : Step w f c) :
    b = c := by
  apply PowerSeries.ext
  intro n
  obtain ⟨e,he⟩ := hb n
  obtain ⟨d,hd⟩ := hc n
  rw [he,hd,map_add,map_add,coeff_X_pow_mul',coeff_X_pow_mul',
    if_neg (Nat.not_succ_le_self n),if_neg (Nat.not_succ_le_self n)]
lemma Step.tail {f : ℕ → S} {b : S} (hs : Step (fun _ => 1) f b) :
    Step (fun _ => 1) (fun i => f (i+1)) (b - f 0) := by
  intro n
  obtain ⟨e,he⟩ := hs (n+1)
  refine ⟨X * e, ?_⟩
  simp only [one_mul] at he ⊢
  rw [he, Finset.sum_range_succ' f (n+1), pow_succ X (n+1)]
  ring
theorem factorization (K : ℕ → ℕ → S) (T L B : ℕ → S) (F H : S)
    (hz : ∀ i, coeff 0 (T i) = 0) (hl : ∀ i, coeff 0 (L i) = 0)
    (last : ∀ j, Step T (K j) (K (j+1) 0))
    (first : ∀ j l, Step L (fun t => K (j+t) l) (K j (l+1) - K j l))
    (total : Step (fun _ => 1) (fun j => K j 0) H)
    (borders : K 0 0 = F ∧ K 0 1 = H ∧ F = 1 + X * H ∧ B 0 = 1)
    (removeMin : ∀ j, ∃ d, Step T (fun i => K j (i+1)) d ∧
        B (j+1) = K (j+1) 0 - X * d) :
    ∃ Y Z : S, H * Y = H - F ∧ F * Z = H ∧
      (∀ j l, K j l = F * Y^j * Z^l) ∧ (∀ j, B j = Y^j) := by
  obtain ⟨k0,k1,fh,b0⟩ := borders
  have unitF : IsUnit F := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [fh,map_add,map_one,map_mul,constantCoeff_X,zero_mul,add_zero]
    exact isUnit_one
  obtain ⟨Y,hY⟩ := (show F ∣ K 1 0 from unitF.dvd)
  obtain ⟨Z,hZ⟩ := (show F ∣ H from unitF.dvd)
  have gy := geometric K T L hz hl last first Y (by rw [hY,k0,mul_comm])
  have gz := vertical K L hl first Y Z gy (by rw [k1,k0,hZ, mul_comm])
  have hy : H * Y = H - F := by
    have hs := total.scale Y
    have eq : (fun j => Y * K j 0) = (fun j => K (j+1) 0) :=
      funext fun j => (gy j 0).symm
    change Step (fun _ => 1) (fun j => Y * K j 0) (Y * H) at hs
    rw [eq] at hs
    have ht := total.tail
    rw [mul_comm, ← k0]
    exact hs.unique ht
  have row : ∀ j, K j 0 = F * Y^j := by
    intro j
    induction j with
    | zero => rw [pow_zero,mul_one,k0]
    | succ j ih => rw [gy,ih,pow_succ]; ring
  have full : ∀ j l, K j l = F * Y^j * Z^l := by
    intro j l
    induction l with
    | zero => rw [pow_zero,mul_one,row]
    | succ l ih => rw [gz,ih,pow_succ]; ring
  refine ⟨Y,Z,hy,hZ.symm,full,?_⟩
  intro j
  cases j with
  | zero => rw [pow_zero,b0]
  | succ j =>
    obtain ⟨d,hd,hb⟩ := removeMin j
    have eq : (fun i => K j (i+1)) = (fun i => Z * K j i) :=
      funext fun i => gz j i
    rw [eq] at hd
    have dd := hd.unique ((last j).scale Z)
    have norm : F - X * (F * Z) = 1 := by rw [← hZ,fh]; ring
    rw [hb,dd,row]
    calc
      _ = (F - X * (F * Z)) * Y ^ (j+1) := by ring
      _ = _ := by rw [norm,one_mul]
def Refinement {ι : Type} (M : ι → ℕ → S) (children : ι → ℕ → Finset ι) : Prop :=
  ∀ s q n, ∃ e : S, M s (q+1) = (∑ u ∈ children s n, M u q) + X^(n+1) * e
theorem tower {ι : Type} (M : ι → ℕ → S) (children : ι → ℕ → Finset ι)
    (R : S) (split : Refinement M children) (one : ∀ s, M s 1 = R * M s 0) :
    ∀ s q, M s q = M s 0 * R^q := by
  have hstep : ∀ q s, M s (q+1) = R * M s q := by
    intro q
    induction q with
    | zero => exact one
    | succ q ih =>
      intro s
      apply PowerSeries.ext
      intro n
      obtain ⟨e,he⟩ := split s (q+1) n
      obtain ⟨d,hd⟩ := split s q n
      rw [he,hd,mul_add,mul_left_comm R (X^(n+1)),map_add,map_add,
        coeff_X_pow_mul',coeff_X_pow_mul',if_neg (Nat.not_succ_le_self n),
        if_neg (Nat.not_succ_le_self n),Finset.mul_sum]
      simp only [ih]
  intro s q
  induction q with
  | zero => rw [pow_zero,mul_one]
  | succ q ih => rw [hstep,ih,pow_succ]; ring
end SkewRecurrences
namespace LastCode
abbrev P (n : ℕ) := Equiv.Perm (Fin n)
variable {n b k l : ℕ}
def atN (p : P n) (i : ℕ) : ℕ := if h : i < n then (p ⟨i,h⟩).val else 0
lemma readFin (p : P n) (i : Fin n) : atN p i.val = (p i).val := dif_pos i.isLt
lemma bound (p : P n) {i : ℕ} (hi : i < n) : atN p i < n := by
  rw [atN, dif_pos hi]; exact Fin.isLt _
lemma inj (p : P n) {i j : ℕ} (hi : i < n) (hj : j < n) (eq : atN p i = atN p j) :
    i = j := by
  rw [atN, dif_pos hi, atN, dif_pos hj] at eq
  exact congrArg Fin.val (p.injective (Fin.ext eq))
lemma onto (p : P n) {v : ℕ} (hv : v < n) : ∃ i, i < n ∧ atN p i = v := by
  obtain ⟨i,hi⟩ := p.surjective ⟨v,hv⟩
  exact ⟨i.val,i.isLt,(readFin p i).trans (congrArg Fin.val hi)⟩
lemma extP {p q : P n} (eq : ∀ i, i < n → atN p i = atN q i) : p = q := by
  apply Equiv.ext
  intro i
  exact Fin.ext (by rw [← readFin, ← readFin]; exact eq i i.isLt)
lemma realize (f : ℕ → ℕ) (hb : ∀ i, i < n → f i < n)
    (hi : ∀ i j, i < n → j < n → f i = f j → i = j) :
    ∃ p : P n, ∀ i, i < n → atN p i = f i := by
  let g : Fin n → Fin n := fun i => ⟨f i, hb _ i.isLt⟩
  have h : Function.Injective g :=
    fun i j eq => Fin.ext (hi _ _ i.isLt j.isLt (congrArg Fin.val eq))
  refine ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨h,rfl⟩),?_⟩
  intro i hi'
  rw [atN,dif_pos hi']; rfl
def Init (y : P n) (l : ℕ) : Prop :=
  ∀ i j, i < j → j < l → atN y i < atN y j
def LowInc (p : P n) (b t : ℕ) : Prop :=
  ∀ i j, i < j → j < b → atN p i ≤ t → atN p j ≤ t → atN p i < atN p j
structure Left (x : P (b+1)) (l : ℕ) : Prop where
  tip : atN x b = l
  ord : LowInc x b l
structure Right (y : P (l+k+1)) : Prop where
  ord : Init y l
  hit : ∃ a, a ≤ k ∧ atN y (l+a) = l+k
structure Split (p : P (b+k+1)) (l : ℕ) : Prop where
  small : ∀ a, a ≤ k → atN p (b+a) ≤ l+k
  hit : ∃ a, a ≤ k ∧ atN p (b+a) = l+k
  ord : LowInc p b (l+k)
def stretch (y : P (l+k+1)) (v : ℕ) := if v < l then atN y v else v+k
structure Join (p : P (b+k+1)) (x : P (b+1)) (y : P (l+k+1)) : Prop where
  front : ∀ i, i < b → atN p i = stretch (l:=l) (k:=k) y (atN x i)
  back : ∀ a, a ≤ k → atN p (b+a) = atN y (l+a)
variable {p : P (b+k+1)} {x : P (b+1)} {y : P (l+k+1)}
lemma Left.ne (u : Left x l) {i : ℕ} (iB : i < b) : atN x i ≠ l := by
  intro e
  have := inj x (show i < b+1 by omega) (show b < b+1 by omega) (e.trans u.tip.symm)
  omega
lemma Right.low (v : Right (l:=l) (k:=k) y) {i : ℕ} (il : i < l) : atN y i < l+k := by
  obtain ⟨a,ak,ha⟩ := v.hit
  have hy := bound y (show i < l+k+1 by omega)
  by_contra bad
  have := inj y (show i < l+k+1 by omega) (show l+a < l+k+1 by omega) (by omega)
  omega
lemma Right.mono (v : Right (l:=l) (k:=k) y) :
    StrictMono (stretch (l:=l) (k:=k) y) := by
  intro i j ij
  unfold stretch
  by_cases h : j < l
  · rw [if_pos h, if_pos (show i < l by omega)]
    exact v.ord i j ij h
  rw [if_neg h]
  split
  · rename_i il
    have := v.low il
    omega
  · omega
lemma right_extend (f : ℕ → ℕ) (sm : ∀ a, a ≤ k → f a ≤ l+k)
    (one : ∀ i j, i ≤ k → j ≤ k → f i = f j → i = j) :
    ∃ y : P (l+k+1), Init y l ∧ ∀ a, a ≤ k → atN y (l+a) = f a := by
  let U := (Finset.range (k+1)).image f
  let V := Finset.range (l+k+1) \ U
  have sub : U ⊆ Finset.range (l+k+1) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (sm j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))
  have cu : U.card = k+1 := by
    refine (Finset.card_image_iff.mpr ?_).trans (Finset.card_range _)
    exact fun i hi j hj e => one _ _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) e
  have cv : V.card = l := by
    unfold V
    rw [Finset.card_sdiff_of_subset sub,Finset.card_range,cu]; omega
  let e := V.orderEmbOfFin cv
  let g := fun i : ℕ => if h : i < l then e ⟨i,h⟩ else f (i-l)
  have lo : ∀ i, i < l → g i ∈ V := by
    intro i h
    unfold g; rw [dif_pos h]; exact V.orderEmbOfFin_mem cv _
  have ord : ∀ i j, i < j → j < l → g i < g j := by
    intro i j ij jl
    unfold g; rw [dif_pos jl,dif_pos (show i < l by omega)]
    exact e.strictMono ij
  have hi : ∀ i, l ≤ i → i < l+k+1 → g i ∈ U := by
    intro i li h
    exact Finset.mem_image.mpr ⟨i-l,Finset.mem_range.mpr (by omega), by simp [g,not_lt.mpr li]⟩
  have hb : ∀ i, i < l+k+1 → g i < l+k+1 := by
    intro i h
    apply Finset.mem_range.mp
    rcases lt_or_ge i l with a|a
    · exact (Finset.mem_sdiff.mp (lo i a)).1
    · exact sub (hi i a h)
  have sep : ∀ i j, i < j → j < l+k+1 → g i ≠ g j := by
    intro i j ij jn eq
    by_cases jl : j < l
    · exact (ord i j ij jl).ne eq
    by_cases il : i < l
    · exact (Finset.mem_sdiff.mp (lo i il)).2 (eq.symm ▸ hi j (by omega) jn)
    unfold g at eq
    rw [dif_neg il,dif_neg jl] at eq
    have := one (i-l) (j-l) (by omega) (by omega) eq
    omega
  obtain ⟨y,hy⟩ := realize g hb (by
    intro i j hi' hj eq
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (sep i j h hj eq)
    · exact h
    · exact False.elim (sep j i h hi' eq.symm))
  refine ⟨y,?_,?_⟩
  · intro i j ij jl
    rw [hy i (by omega),hy j (by omega)]
    exact ord i j ij jl
  · intro a ak
    rw [hy _ (by omega)]
    simp [g]
lemma right_unique {y' : P (l+k+1)} (hy : Init y l) (hy' : Init y' l)
    (eq : ∀ a, a ≤ k → atN y (l+a) = atN y' (l+a)) : y = y' := by
  have tail : ∀ i, l ≤ i → i < l+k+1 → atN y i = atN y' i := by
    intro i li ih
    simpa only [Nat.add_sub_of_le li] using eq (i-l) (by omega)
  apply extP
  intro i
  induction i using Nat.strong_induction_on with
  | h i prev =>
    intro hin
    by_cases il : i < l
    · obtain ⟨j,jn,hj⟩ := onto y' (bound y hin)
      obtain ⟨a,an,ha⟩ := onto y (bound y' hin)
      have ji : ¬j < i := fun ji =>
        ji.ne (inj y jn hin ((prev j ji jn).trans hj))
      have ai : ¬a < i := fun ai =>
        ai.ne (inj y' an hin ((prev a ai an).symm.trans ha))
      have jl : j < l := lt_of_not_ge (fun lj =>
        (ne_of_lt (lt_of_lt_of_le il lj)) (inj y hin jn (hj.symm.trans (tail j lj jn).symm)))
      have al : a < l := lt_of_not_ge (fun la =>
        (ne_of_lt (lt_of_lt_of_le il la)) (inj y' hin an (ha.symm.trans (tail a la an))))
      by_cases ij : i = j
      · subst j; exact hj.symm
      by_cases ia : i = a
      · subst a; exact ha
      have := hy' i j (by omega) jl
      have := hy i a (by omega) al
      omega
    · exact tail i (by omega) hin
lemma Join.toSplit (j : Join p x y) (u : Left x l) (v : Right y) : Split p l := by
  have tip : stretch y l = l+k := by simp [stretch]
  constructor
  · intro a ak
    rw [j.back a ak]
    exact Nat.le_of_lt_succ (bound y (by omega))
  · obtain ⟨a,ak,ha⟩ := v.hit
    exact ⟨a,ak,(j.back a ak).trans ha⟩
  · intro i r ir rb h1 h2
    rw [j.front i (by omega)] at h1 ⊢
    rw [j.front r rb] at h2 ⊢
    exact v.mono (u.ord i r ir rb (v.mono.le_iff_le.mp (h1.trans_eq tip.symm))
      (v.mono.le_iff_le.mp (h2.trans_eq tip.symm)))
lemma combine (u : Left x l) (v : Right y) :
    ∃ p : P (b+k+1), Join p x y := by
  let g (i : ℕ) := if i < b then stretch y (atN x i) else atN y (l+(i-b))
  have sep : ∀ i a, i < b → a ≤ k → stretch y (atN x i) ≠ atN y (l+a) := by
    intro i a ib ak
    have ne := u.ne ib
    unfold stretch
    split
    · rename_i il
      intro he
      have := inj y (show atN x i < l+k+1 by omega) (show l+a < l+k+1 by omega) he
      omega
    · have := bound y (show l+a < l+k+1 by omega)
      omega
  have lb : l < b+1 := u.tip ▸ bound x (show b < b+1 by omega)
  have hb : ∀ i, i < b+k+1 → g i < b+k+1 := by
    intro i ir
    unfold g
    split
    · rename_i ib
      have := bound x (show i < b+1 by omega)
      unfold stretch
      split
      · rename_i il
        have := v.low il
        omega
      · omega
    · have := bound y (show l+(i-b) < l+k+1 by omega)
      omega
  obtain ⟨p,hp⟩ := realize g hb (by
    intro i r hi hr eq
    unfold g at eq
    split at eq <;> split at eq
    · exact inj x (by omega) (by omega) (v.mono.injective eq)
    · exact False.elim (sep i (r-b) (by omega) (by omega) eq)
    · exact False.elim (sep r (i-b) (by omega) (by omega) eq.symm)
    · have := inj y (show l+(i-b) < l+k+1 by omega) (show l+(r-b) < l+k+1 by omega) eq
      omega)
  refine ⟨p,?_,?_⟩
  · intro i ib
    rw [hp _ (by omega)]
    simp [g,ib]
  · intro a ak
    rw [hp _ (by omega)]
    simp [g]
lemma Join.unique (j : Join p x y) {p' : P (b+k+1)} (j' : Join p' x y) : p = p' := by
  apply extP
  intro i h
  by_cases ib : i < b
  · rw [j.front _ ib,j'.front _ ib]
  · have e := (j.back (i-b) (by omega)).trans (j'.back (i-b) (by omega)).symm
    simpa only [Nat.add_sub_of_le (show b ≤ i by omega)] using e
lemma Join.uniqueFactors (j : Join p x y) (u : Left x l) (v : Right y)
    {x' : P (b+1)} {y' : P (l+k+1)} (j' : Join p x' y') (u' : Left x' l) (v' : Right y') :
    x = x' ∧ y = y' := by
  have ey := right_unique v.ord v'.ord (fun a h => (j.back a h).symm.trans (j'.back a h))
  subst y'
  refine ⟨extP ?_,rfl⟩
  intro i hi
  by_cases h : i < b
  · exact v.mono.injective ((j.front i h).symm.trans (j'.front i h))
  · have : i = b := by omega
    subst i; rw [u.tip,u'.tip]
lemma split_exists (D : Split p l) :
    ∃ (x : P (b+1)) (y : P (l+k+1)), Left x l ∧ Right y ∧ Join p x y := by
  obtain ⟨y,ord,back⟩ := right_extend (fun a => atN p (b+a)) D.small (by
    intro i j hi hj h
    exact Nat.add_left_cancel (inj p (show b+i < b+k+1 by omega)
      (show b+j < b+k+1 by omega) h))
  obtain ⟨a,ak,ha⟩ := D.hit
  have lb : l ≤ b := by
    have := bound p (show b+a < b+k+1 by omega)
    omega
  have v : Right y := ⟨ord,a,ak,(back a ak).trans ha⟩
  have pre : ∀ i, i < b → ∃ r, r < b+1 ∧ r ≠ l ∧ stretch y r = atN p i := by
    intro i ib
    by_cases low : atN p i ≤ l+k
    · obtain ⟨r,rn,hr⟩ := onto y (Nat.lt_succ_of_le low)
      have rl : r < l := by
        by_contra bad
        have aux := back (r-l) (by omega)
        rw [Nat.add_sub_of_le (show l ≤ r by omega)] at aux
        have := inj p (show i < b+k+1 by omega) (show b+(r-l)<b+k+1 by omega)
          (hr.symm.trans aux)
        omega
      exact ⟨r,by omega,by omega,by simp [stretch,rl,hr]⟩
    · have := bound p (show i < b+k+1 by omega)
      refine ⟨atN p i-k,by omega,by omega,?_⟩
      rw [stretch,if_neg (by omega)]
      omega
  let g := fun i : ℕ => if h : i < b then (pre i h).choose else l
  have tip : g b = l := by simp [g]
  have front : ∀ i, i < b → g i < b+1 ∧ g i ≠ l ∧ stretch y (g i) = atN p i := by
    intro i hi
    simp only [g,dif_pos hi]; exact (pre i hi).choose_spec
  have bn : ∀ i, i < b+1 → g i < b+1 := by
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
    · exact (front _ h).1
    · omega
  obtain ⟨x,hx⟩ := realize g bn (by
    intro i j hi hj he
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl <;>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h'|e
    · apply inj p (show i < b+k+1 by omega) (show j < b+k+1 by omega)
      rw [← (front i h).2.2,← (front j h').2.2,he]
    · subst j
      exact False.elim ((front i h).2.1 (he.trans tip))
    · exact False.elim ((front j h').2.1 (he.symm.trans tip))
    · exact e.symm)
  have j : Join p x y := by
    refine ⟨?_,fun i hi => (back i hi).symm⟩
    intro i hi
    rw [hx i (by omega)]
    exact (front i hi).2.2.symm
  refine ⟨x,y,⟨(hx b (by omega)).trans tip,?_⟩,v,j⟩
  intro i r ir rb il rl
  have t : stretch y l = l+k := by simp [stretch]
  apply v.mono.lt_iff_lt.mp
  rw [← j.front i (by omega),← j.front r rb]
  apply D.ord i r ir rb
  · rw [j.front i (by omega),← t]; exact v.mono.monotone il
  · rw [j.front r rb,← t]; exact v.mono.monotone rl
end LastCode
namespace LastCode
open SkewGluing
open OMA.S_oeis_a022558 (AvoidsPattern)
variable {n b k l m : ℕ} {p : P (b+k+1)} {x : P (b+1)} {y : P (l+k+1)}
def Valid (q : P n) : Prop :=
  AvoidsPattern q ![2,1,4,3] ∧ AvoidsPattern q ![4,1,5,2,6,3]
def Peak (q : P n) (m : ℕ) : Prop := m < n ∧ atN q m + 1 = n
def Above (q : P n) (m b t : ℕ) : Prop :=
  ∀ i, m ≤ i → i < b → t < atN q i
lemma peak_unique {q : P n} {m m' : ℕ} (u : Peak q m) (v : Peak q m') : m = m' :=
  inj q u.1 v.1 (by have := u.2; have := v.2; omega)
lemma Join.front_rel (j : Join p x y) (v : Right y) {i r : ℕ}
    (ib : i < b) (rb : r < b) :
    atN p i < atN p r ↔ atN x i < atN x r := by
  rw [j.front i ib, j.front r rb]
  exact v.mono.lt_iff_lt
lemma Join.gap (j : Join p x y) (v : Right y) :
    Above p m b (l+k) ↔ Above x m b l := by
  have tip : stretch y l = l+k := by simp [stretch]
  unfold Above
  exact forall_congr' fun i => imp_congr_right fun _ => imp_congr_right fun ib => by
    rw [j.front i ib,← tip]
    exact v.mono.lt_iff_lt
lemma Join.peak (j : Join p x y) (v : Right y) (mb : m < b) (lb : l < b) :
    Peak p m ↔ Peak x m := by
  have hv := v.mono.injective
  have h : stretch y b = b+k := by simp [stretch,not_lt.mpr lb.le]
  unfold Peak
  rw [j.front m mb]
  have eq : stretch y (atN x m) = b+k ↔ atN x m = b := by
    rw [← h]; exact hv.eq_iff
  omega
lemma Join.selectLeft (j : Join p x y) (u : Left x l) (v : Right y)
    {z : Fin (b+k+1)} (bz : b ≤ z.val) (zt : (p z).val = l+k) :
    ∃ e, Selection p (fun i => i.val < b ∨ i = z) x e := by
  let f (i : Fin (b+1)) : Fin (b+k+1) := if h : i.val < b then ⟨i.val,by omega⟩ else z
  have mono : StrictMono f := by
    intro i r ir
    unfold f
    split <;> split <;> simp only [Fin.lt_def] <;> omega
  have val : ∀ i : Fin (b+1), (p (f i)).val = stretch y (x i).val := by
    intro i
    unfold f
    split
    · rename_i ib
      rw [← readFin,← readFin x]
      exact j.front i.val ib
    · have h : i.val = b := by omega
      rw [zt, ← readFin x,h,u.tip]
      simp [stretch]
  refine ⟨OrderEmbedding.ofStrictMono f mono,?_,?_⟩
  · intro i
    change (i.val < b ∨ i = z) ↔ ∃ r, f r = i
    constructor
    · rintro (h|rfl)
      · exact ⟨⟨i.val,by omega⟩,by simp [f,h]⟩
      · exact ⟨Fin.last b,by simp [f]⟩
    · rintro ⟨r,rfl⟩
      unfold f; split <;> simp_all only [or_true, true_or, eq_self]
  · intro i r
    change (x i).val < (x r).val ↔ (p (f i)).val < (p (f r)).val
    rw [val,val]
    exact v.mono.lt_iff_lt.symm
lemma Join.selectRight (j : Join p x y) (u : Left x l) (v : Right y) :
    ∃ e, Selection p (fun i => (p i).val ≤ l+k) y e := by
  have lb : l < b+1 := u.tip ▸ bound x (show b < b+1 by omega)
  let f (i : Fin (l+k+1)) := p.symm ⟨(y i).val,by omega⟩
  have val : ∀ i, (p (f i)).val = (y i).val := by
    intro i; simp [f]
  have back : ∀ i : Fin (l+k+1), l ≤ i.val → (f i).val = b+(i.val-l) := by
    intro i li
    have eq := j.back (i.val-l) (by omega)
    rw [Nat.add_sub_of_le li,readFin] at eq
    exact inj p (f i).isLt (by omega) ((readFin p _).trans ((val i).trans eq.symm))
  have pre : ∀ i : Fin (l+k+1), i.val < l → (f i).val < b := by
    intro i il
    by_contra h
    have eq := j.back ((f i).val-b) (by omega)
    rw [Nat.add_sub_of_le (show b ≤ (f i).val by omega),readFin,val] at eq
    have := inj y i.isLt (by omega) ((readFin y i).trans eq)
    omega
  have mono : StrictMono f := by
    intro i r ir
    by_cases hi : i.val < l
    · by_cases hr : r.val < l
      · have lt := v.ord _ _ ir hr
        rw [readFin,readFin] at lt
        have ne : f i ≠ f r := by
          intro e
          rw [← val,← val,e] at lt
          omega
        by_contra bad
        have lt' := (j.toSplit u v).ord (f r).val (f i).val (by omega) (pre i hi)
          (by rw [readFin,val]; omega) (by rw [readFin,val]; omega)
        rw [readFin,readFin,val,val] at lt'
        omega
      · have := pre i hi
        have := back r (by omega)
        omega
    · have := back i (by omega)
      have := back r (by omega)
      omega
  refine ⟨OrderEmbedding.ofStrictMono f mono,?_,?_⟩
  · intro i
    change (p i).val ≤ l+k ↔ ∃ r, f r = i
    constructor
    · intro hi
      obtain ⟨r,hr⟩ := y.surjective ⟨(p i).val,by omega⟩
      exact ⟨r,p.injective (Fin.ext ((val r).trans (congrArg Fin.val hr)))⟩
    · rintro ⟨r,rfl⟩
      rw [val]; omega
  · intro i r
    change (y i).val < (y r).val ↔ (p (f i)).val < (p (f r)).val
    rw [val,val]
lemma buildBlock {a : ℕ} (mb : m < b) (ak : a ≤ k) (ha : atN p (b+a) = l+k)
    (sm : ∀ i, i ≤ k → atN p (b+i) ≤ l+k) (gap : Above p m b (l+k)) :
    Block (values p) ⟨m,by omega⟩ ⟨b,by omega⟩ ⟨b+a,by omega⟩ := by
  constructor
  · exact fun i r e => p.injective (Fin.ext e)
  · exact mb
  · exact Nat.le_add_right b a
  · intro i hi
    have eq := sm (i.val-b) (by omega)
    rw [Nat.add_sub_of_le (show b ≤ i.val from hi),readFin,← ha] at eq
    rw [atN,dif_pos (show b+a < b+k+1 by omega)] at eq
    exact eq
  · intro i mi ib
    have eq := gap i.val mi ib
    rw [readFin,← ha,atN,dif_pos (show b+a < b+k+1 by omega)] at eq
    exact eq
theorem forceOrdered (good : Valid p) {a : ℕ} (mb : m < b) (ak : a ≤ k)
    (ha : atN p (b+a) = l+k) (sm : ∀ i, i ≤ k → atN p (b+i) ≤ l+k)
    (gap : Above p m b (l+k)) : LowInc p b (l+k) := by
  have ord := ((lastBlock (buildBlock mb ak ha sm gap)).mp ((official p).mp good)).1
  intro i r ir rb il rl
  rw [atN,dif_pos (show i < b+k+1 by omega)] at il ⊢
  rw [atN,dif_pos (show r < b+k+1 by omega)] at rl ⊢
  rw [atN,dif_pos (show b+a < b+k+1 by omega)] at ha
  rw [← ha] at il rl
  exact ord ⟨i,by omega⟩ ⟨r,by omega⟩ ir rb il rl
theorem Join.avoid (j : Join p x y) (u : Left x l) (v : Right y)
    (mb : m < b) (gap : Above p m b (l+k)) :
    Valid p ↔ Valid x ∧ Valid y := by
  have D := j.toSplit u v
  obtain ⟨a,ak,ha⟩ := D.hit
  have block := buildBlock mb ak ha D.small gap
  let z : Fin (b+k+1) := ⟨b+a,by omega⟩
  have hv : (p z).val = l+k := (readFin p z).symm.trans ha
  obtain ⟨_,hx⟩ := j.selectLeft u v (z:=z) (by unfold z; simp) hv
  obtain ⟨_,hy⟩ := j.selectRight u v
  have ord : OrderedBelow (values p) ⟨b,by omega⟩ z := by
    intro i r ir rb il rl
    unfold values at *
    rw [hv] at il rl
    simpa only [readFin] using D.ord i.val r.val ir rb
      (by rw [readFin]; exact il) (by rw [readFin]; exact rl)
  unfold Valid
  rw [official p, lastBlock block, hx.clean,hy.clean]
  change (OrderedBelow (values p) ⟨b,by omega⟩ z ∧ _ ∧
    Clean (values p) (fun i => (p i).val ≤ (p z).val)) ↔ _
  rw [hv, and_iff_right ord]
  rfl
def Cut (q : P n) (a b i : ℕ) : Prop :=
  a ≤ i ∧ i < b ∧ ∀ r s, a ≤ r → r < i → i ≤ s → s < b → atN q s < atN q r
open scoped Classical in
noncomputable def slots (q : P n) (a b : ℕ) : Finset ℕ :=
  (Finset.range b).filter (Cut q a b)
lemma in_slots {q : P n} {a d i : ℕ} : i ∈ slots q a d ↔ Cut q a d i := by
  classical
  simp only [slots,Finset.mem_filter,Finset.mem_range]
  exact ⟨And.right,fun h => ⟨h.2.1,h⟩⟩
lemma Join.cuts (j : Join p x y) (v : Right y) (a : ℕ) :
    slots p a b = slots x a b := by
  ext i
  rw [in_slots,in_slots]
  unfold Cut
  refine and_congr_right fun _ => and_congr_right fun ib => ?_
  exact forall_congr' fun r => forall_congr' fun s =>
    imp_congr_right fun _ => imp_congr_right fun ri =>
      imp_congr_right fun _ => imp_congr_right fun sb => j.front_rel v sb (lt_trans ri ib)
def Window (q : P n) (start length : ℕ) (i : Fin length) := atN q (start+i.val)
lemma Join.window (j : Join p x y) : Window p b (k+1) = Window y l (k+1) :=
  funext fun i => j.back _ (Nat.le_of_lt_succ i.isLt)
def Segment (q : P n) (b t r : ℕ) : Prop :=
  ∃ m, m < b ∧ Peak q m ∧ Above q m b t ∧ (slots q (m+1) b).card = r
lemma Join.segment (j : Join p x y) (v : Right y) (lb : l < b) (r : ℕ) :
    Segment p b (l+k) r ↔ Segment x b l r := by
  unfold Segment
  refine exists_congr fun m => and_congr_right fun mb => ?_
  rw [j.peak v mb lb,j.gap v,j.cuts v]
def K (x : P (b+1)) (l r : ℕ) : Prop := Left x l ∧ Segment x b l r ∧ Valid x
def T (y : P (l+k+1)) (W : (Fin (k+1) → ℕ) → Prop) : Prop :=
  Right y ∧ W (Window y l (k+1)) ∧ Valid y
def Fibre (p : P (b+k+1)) (l r : ℕ) (W : (Fin (k+1) → ℕ) → Prop) : Prop :=
  Valid p ∧ Segment p b (l+k) r ∧
  (∀ a, a ≤ k → atN p (b+a) ≤ l+k) ∧
  (∃ a, a ≤ k ∧ atN p (b+a) = l+k) ∧ W (Window p b (k+1))
variable {r : ℕ} {W : (Fin (k+1) → ℕ) → Prop}
theorem Join.factor (j : Join p x y) (u : Left x l) (v : Right y) (lb : l < b) :
    Fibre p l r W ↔ K x l r ∧ T y W := by
  have raw := j.toSplit u v
  constructor
  · rintro ⟨good,seg,_,_,test⟩
    have seg' := (j.segment v lb r).mp seg
    obtain ⟨m,mb,_,gap,_⟩ := seg
    obtain ⟨cx,cy⟩ := (j.avoid u v mb gap).mp good
    exact ⟨⟨u,seg',cx⟩,⟨v,j.window ▸ test,cy⟩⟩
  · rintro ⟨⟨_,seg,cx⟩,⟨_,test,cy⟩⟩
    have seg' := (j.segment v lb r).mpr seg
    refine ⟨?_,seg',raw.small,raw.hit,j.window.symm ▸ test⟩
    obtain ⟨m,mb,_,gap,_⟩ := seg'
    exact (j.avoid u v mb gap).mpr ⟨cx,cy⟩
theorem Fibre.raw (h : Fibre p l r W) : Split p l := by
  obtain ⟨good,⟨m,mb,_,gap,_⟩,sm,hit,_⟩ := h
  obtain ⟨a,ak,ha⟩ := hit
  exact ⟨sm,⟨a,ak,ha⟩,forceOrdered good mb ak ha sm gap⟩
abbrev Pair (b k l r : ℕ) (W : (Fin (k+1) → ℕ) → Prop) :=
  {x : P (b+1) // K x l r} × {y : P (l+k+1) // T y W}
theorem assembly (lb : l < b) (a : Pair b k l r W) :
    ∃ p : {p : P (b+k+1) // Fibre p l r W}, Join p.val a.1.val a.2.val := by
  obtain ⟨p,j⟩ := combine a.1.property.1 a.2.property.1
  exact ⟨⟨p,(j.factor a.1.property.1 a.2.property.1 lb).mpr ⟨a.1.property,a.2.property⟩⟩,j⟩
noncomputable def blockEquiv (lb : l < b) (r k : ℕ) (W : (Fin (k+1) → ℕ) → Prop) :
    Pair b k l r W ≃ {p : P (b+k+1) // Fibre p l r W} := by
  let f := fun a : Pair b k l r W => (assembly lb a).choose
  have spec : ∀ a, Join (f a).val a.1.val a.2.val := fun a => (assembly lb a).choose_spec
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a a' e
    have j := spec a'
    rw [← e] at j
    obtain ⟨h1,h2⟩ := (spec a).uniqueFactors a.1.property.1 a.2.property.1 j
      a'.1.property.1 a'.2.property.1
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  · intro p
    obtain ⟨x,y,u,v,j⟩ := split_exists p.property.raw
    have eq := (j.factor u v lb).mp p.property
    let a : Pair b k l r W := (⟨x,eq.1⟩,⟨y,eq.2⟩)
    exact ⟨a,Subtype.ext ((spec a).unique j)⟩
theorem blockProduct (lb : l < b) (r k : ℕ) (W : (Fin (k+1) → ℕ) → Prop) :
    Nat.card {p : P (b+k+1) // Fibre p l r W} =
      Nat.card {x : P (b+1) // K x l r} * Nat.card {y : P (l+k+1) // T y W} := by
  rw [← Nat.card_congr (blockEquiv lb r k W)]
  exact Nat.card_prod _ _
end LastCode
namespace LastCode
variable {n b a i r l t k : ℕ} {p : P n} {flag : Bool}
lemma Cut.before (cb : Cut p a n b) (ib : i < b) :
    Cut p a n i ↔ Cut p a b i := by
  obtain ⟨ab,bn,sep⟩ := cb
  constructor
  · rintro ⟨ai,_,h⟩
    exact ⟨ai,ib,fun x y ax xi iy yb => h x y ax xi iy (lt_trans yb bn)⟩
  · rintro ⟨ai,_,h⟩
    refine ⟨ai,lt_trans ib bn,?_⟩
    intro x y ax xi iy yn
    rcases lt_or_ge y b with yb|yb
    · exact h x y ax xi iy yb
    · exact sep x y ax (lt_trans xi ib) yb yn
lemma Cut.after (cb : Cut p a n b) (bi : b < i) :
    Cut p a n i ↔ Cut p b n i := by
  obtain ⟨ab,_,sep⟩ := cb
  constructor
  · rintro ⟨_,inn,h⟩
    exact ⟨bi.le,inn,fun x y bx xi iy yn => h x y (ab.trans bx) xi iy yn⟩
  · rintro ⟨_,inn,h⟩
    refine ⟨ab.trans bi.le,inn,?_⟩
    intro x y ax xi iy yn
    rcases lt_or_ge x b with xb|xb
    · exact sep x y ax xb (bi.le.trans iy) yn
    · exact h x y xb xi iy yn
def Atom (p : P n) (b : ℕ) : Prop := ∀ i, b < i → ¬Cut p b n i
def Last (p : P n) (a b : ℕ) : Prop := Cut p a n b ∧ Atom p b
lemma Last.greatest (h : Last p a b) (hi : Cut p a n i) : i ≤ b :=
  le_of_not_gt fun bi => h.2 i bi ((h.1.after bi).mp hi)
lemma Last.count (h : Last p a b) :
    (slots p a n).card = (slots p a b).card + 1 := by
  have eq : slots p a n = insert b (slots p a b) := by
    ext i
    rw [Finset.mem_insert,in_slots,in_slots]
    constructor
    · intro hi
      rcases (h.greatest hi).eq_or_lt with e|ib
      · exact .inl e
      · exact .inr ((h.1.before ib).mp hi)
    · rintro (rfl|hi)
      · exact h.1
      · exact (h.1.before hi.2.1).mpr hi
  rw [eq,Finset.card_insert_of_notMem]
  exact fun hi => (lt_irrefl b) (in_slots.mp hi).2.1
lemma pickLast (h : 0 < (slots p a n).card) : ∃ b, Last p a b := by
  have ex := Finset.card_pos.mp h
  let b := (slots p a n).max' ex
  have cut : Cut p a n b := in_slots.mp (Finset.max'_mem _ _)
  refine ⟨b,cut,?_⟩
  intro i bi hi
  exact not_le.mpr bi (Finset.le_max' _ i (in_slots.mpr ((cut.after bi).mpr hi)))
def MinTest (p : P n) (a : ℕ) (flag : Bool) : Prop :=
  flag = true → ∃ i, a ≤ i ∧ i < n ∧ atN p i = 0
lemma Cut.minimum (cb : Cut p a n b) : MinTest p a flag ↔ MinTest p b flag := by
  constructor
  · intro h f
    obtain ⟨i,ai,inn,hi⟩ := h f
    refine ⟨i,?_,inn,hi⟩
    by_contra bad
    have := cb.2.2 i b ai (by omega) le_rfl cb.2.1
    omega
  · intro h f
    obtain ⟨i,bi,inn,hi⟩ := h f
    exact ⟨i,cb.1.trans bi,inn,hi⟩
def Class (p : P n) (r : ℕ) (flag : Bool) : Prop :=
  Valid p ∧ ∃ m, Peak p m ∧ (slots p (m+1) n).card = r ∧ MinTest p (m+1) flag
def Part (p : P n) (b r : ℕ) (flag : Bool) : Prop :=
  Valid p ∧ ∃ m, Peak p m ∧ Last p (m+1) b ∧
    (slots p (m+1) b).card = r ∧ MinTest p b flag
theorem partitionLast : Class p (r+1) flag ↔ ∃ b, b < n ∧ Part p b r flag := by
  constructor
  · rintro ⟨good,m,mx,card,mt⟩
    obtain ⟨b,h⟩ := pickLast (show 0 < (slots p (m+1) n).card by omega)
    have cnt := h.count
    exact ⟨b,h.1.2.1,good,m,mx,h,by omega,h.1.minimum.mp mt⟩
  · rintro ⟨b,_,good,m,mx,h,cnt,mt⟩
    exact ⟨good,m,mx,by rw [h.count,cnt],h.1.minimum.mpr mt⟩
lemma Part.unique {d : ℕ} (hb : Part p b r flag) (hd : Part p d r flag) : b = d := by
  obtain ⟨_,m,mx,lb,_⟩ := hb
  obtain ⟨_,s,sx,ld,_⟩ := hd
  have := peak_unique mx sx
  subst s
  exact le_antisymm (ld.greatest lb.1) (lb.greatest ld.1)
structure Maximum (p : P n) (b t : ℕ) : Prop where
  all : ∀ i, b ≤ i → i < n → atN p i ≤ t
  hit : ∃ i, b ≤ i ∧ i < n ∧ atN p i = t
lemma Maximum.unique {t' : ℕ} (u : Maximum p b t) (v : Maximum p b t') : t = t' := by
  obtain ⟨i,bi,inn,hi⟩ := u.hit
  obtain ⟨j,bj,jn,hj⟩ := v.hit
  have := u.all j bj jn
  have := v.all i bi inn
  omega
lemma Maximum.size (u : Maximum p b t) : n-b ≤ t+1 := by
  let f : Fin (n-b) → Fin (t+1) := fun i =>
    ⟨atN p (b+i.val),Nat.lt_succ_of_le (u.all _ (by omega) (by omega))⟩
  have hf : Function.Injective f := by
    intro i j eq
    have val : atN p (b+i.val) = atN p (b+j.val) := congrArg Fin.val eq
    exact Fin.ext (Nat.add_left_cancel (inj p (by omega) (by omega) val))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
lemma maxExists (p : P n) (bn : b < n) : ∃ t, Maximum p b t := by
  let I := (Finset.range n).filter fun i => b ≤ i
  have mb : b ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr bn,le_rfl⟩
  obtain ⟨i,hi,top⟩ := I.exists_max_image (atN p) ⟨b,mb⟩
  obtain ⟨inn,bi⟩ := Finset.mem_filter.mp hi
  exact ⟨atN p i, fun j bj jn => top j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr jn,bj⟩),
    i,bi,Finset.mem_range.mp inn,rfl⟩
def Piece (p : P n) (b l r : ℕ) (flag : Bool) : Prop :=
  Part p b r flag ∧ Maximum p b (l+(n-(b+1)))
theorem partitionRank : Part p b r flag ↔ ∃ l, l < b ∧ Piece p b l r flag := by
  constructor
  · intro h
    obtain ⟨_,m,⟨mn,mx⟩,last,_⟩ := id h
    have bn := last.1.2.1
    have mb := last.1.1
    obtain ⟨t,u⟩ := maxExists p bn
    have size := u.size
    obtain ⟨i,bi,inn,hi⟩ := u.hit
    have ne : m ≠ i := by omega
    have different : atN p m ≠ atN p i := fun e => ne (inj p mn inn e)
    have := bound p inn
    refine ⟨t-(n-(b+1)),by omega,h,?_⟩
    rwa [Nat.sub_add_cancel (show n-(b+1) ≤ t by omega)]
  · rintro ⟨_,_,h,_⟩
    exact h
lemma Piece.unique {l' : ℕ} (u : Piece p b l r flag) (v : Piece p b l' r flag) :
    l = l' := Nat.add_right_cancel (u.2.unique v.2)
def LastWindow (flag : Bool) (w : Fin (k+1) → ℕ) : Prop :=
  (∀ i : Fin (k+1), 0 < i.val → ¬∀ u v : Fin (k+1), u < i → i ≤ v → w v < w u) ∧
  (flag = true → ∃ i, w i = 0)
lemma window_iff {p : P (b+k+1)} :
    LastWindow flag (Window p b (k+1)) ↔ Atom p b ∧ MinTest p b flag := by
  unfold LastWindow Window Atom MinTest
  constructor
  · rintro ⟨hw,hm⟩
    constructor
    · intro i bi cut
      have inn := cut.2.1
      apply hw ⟨i-b,by omega⟩ (by simp;omega)
      intro u v ui iv
      change u.val < i-b at ui
      change i-b ≤ v.val at iv
      exact cut.2.2 (b+u.val) (b+v.val) (by omega) (by omega) (by omega) (by omega)
    · intro f
      obtain ⟨i,hi⟩ := hm f
      exact ⟨b+i.val,by omega,by omega,hi⟩
  · rintro ⟨ha,hm⟩
    constructor
    · intro i ip h
      apply ha (b+i.val) (by omega)
      refine ⟨by omega,by omega,?_⟩
      intro u v bu ui iv vn
      have val := h ⟨u-b,by omega⟩ ⟨v-b,by omega⟩
        (show u-b < i.val by omega) (show i.val ≤ v-b by omega)
      simp only [Nat.add_sub_of_le bu,Nat.add_sub_of_le (show b ≤ v by omega)] at val
      exact val
    · intro f
      obtain ⟨i,bi,inn,hi⟩ := hm f
      exact ⟨⟨i-b,by omega⟩,by simpa only [Nat.add_sub_of_le bi] using hi⟩
theorem piece_iff {p : P (b+k+1)} :
    Piece p b l r flag ↔ Fibre p l r (LastWindow flag) := by
  unfold Piece
  rw [show b+k+1-(b+1) = k by omega]
  constructor
  · rintro ⟨⟨good,m,mx,⟨cut,atom⟩,cnt,mt⟩,maxi⟩
    have mb := cut.1
    obtain ⟨z,bz,zn,hz⟩ := maxi.hit
    have gap : Above p m b (l+k) := by
      intro i mi ib
      rcases mi.eq_or_lt with e|lt
      · subst i
        have diff := inj p mx.1 zn
        have := mx.2
        have := bound p zn
        omega
      · rw [← hz]
        exact cut.2.2 i z lt ib bz zn
    refine ⟨good,⟨m,mb,mx,gap,cnt⟩,fun i ik => maxi.all _ (by omega) (by omega),
      ⟨z-b,by omega,?_⟩,window_iff.mpr ⟨atom,mt⟩⟩
    rwa [Nat.add_sub_of_le bz]
  · rintro ⟨good,⟨m,mb,mx,gap,cnt⟩,sm,⟨a,ak,ha⟩,hw⟩
    have h : ∀ i, b ≤ i → i < b+k+1 → atN p i ≤ l+k := by
      intro i bi inn
      simpa only [Nat.add_sub_of_le bi] using sm (i-b) (by omega)
    have cut : Cut p (m+1) (b+k+1) b := by
      refine ⟨mb,by omega,?_⟩
      exact fun i j mi ib bj jn => lt_of_le_of_lt (h j bj jn) (gap i (by omega) ib)
    obtain ⟨atom,mt⟩ := window_iff.mp hw
    exact ⟨⟨good,m,mx,⟨cut,atom⟩,cnt,mt⟩,h,b+a,by omega,by omega,ha⟩
theorem count_partition {α : Type} [Fintype α] (A : α → Prop)
    (B : ℕ → α → Prop) (n : ℕ) (split : ∀ x, A x ↔ ∃ i, i < n ∧ B i x)
    (unique : ∀ x i j, B i x → B j x → i = j) :
    Nat.card {x // A x} = ∑ i ∈ Finset.range n, Nat.card {x // B i x} := by
  classical
  have count : ∀ P : α → Prop, Nat.card {x // P x} = ∑ x, if P x then (1 : ℕ) else 0 := by
    intro P
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.sum_boole,Nat.cast_id]
  simp only [count]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : A x
  · obtain ⟨i,hi,u⟩ := (split x).mp h
    rw [if_pos h, Finset.sum_eq_single i, if_pos u]
    · intro j _ ne
      exact if_neg (fun bj => ne (unique x j i bj u))
    · exact fun bad => False.elim (bad (Finset.mem_range.mpr hi))
  · rw [if_neg h]
    symm
    exact Finset.sum_eq_zero fun i hi => if_neg (fun bi =>
      h ((split x).mpr ⟨i,Finset.mem_range.mp hi,bi⟩))
noncomputable def kCount (b l r : ℕ) := Nat.card {x : P (b+1) // K x l r}
noncomputable def tCount (l k : ℕ) (flag : Bool) :=
  Nat.card {y : P (l+k+1) // T y (LastWindow flag)}
noncomputable def cCount (n r : ℕ) (flag : Bool) := Nat.card {p : P n // Class p r flag}
lemma piece_count (lb : l < b) (bn : b < n) :
    Nat.card {p : P n // Piece p b l r flag} =
      kCount b l r * tCount l (n-(b+1)) flag := by
  let k := n-(b+1)
  have eq : n = b+k+1 := by unfold k; omega
  change _ = _ * tCount l k flag
  conv_lhs => rw [eq]
  have e : (fun p : P (b+k+1) => Piece p b l r flag) =
      (fun p => Fibre p l r (LastWindow flag)) := funext fun _ => propext piece_iff
  rw [e]
  exact blockProduct lb r k (LastWindow flag)
theorem lastRecurrence (n r : ℕ) (flag : Bool) :
    cCount n (r+1) flag =
      ∑ b ∈ Finset.range n, ∑ l ∈ Finset.range b,
        kCount b l r * tCount l (n-(b+1)) flag := by
  unfold cCount
  rw [count_partition _ (fun b p => Part p b r flag) n (fun _ => partitionLast)
    (fun _ _ _ => Part.unique)]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [count_partition _ (fun l p => Piece p b l r flag) b (fun _ => partitionRank)
    (fun _ _ _ => Piece.unique)]
  exact Finset.sum_congr rfl fun l hl => piece_count (Finset.mem_range.mp hl) (Finset.mem_range.mp hb)
end LastCode
namespace LastCode
open SkewGluing
variable {n a v i : ℕ} {p : P n} {q : P (n+1)}
def up (t i : ℕ) := if i < t then i else i+1
def down (t i : ℕ) := if i < t then i else i-1
lemma up_mono (t : ℕ) : StrictMono (up t) := by
  intro i j ij
  unfold up; split <;> split <;> omega
lemma up_ne (a i : ℕ) : up a i ≠ a := by unfold up; split <;> omega
lemma up_bd (a : ℕ) (hi : i < n) : up a i < n+1 := by unfold up; split <;> omega
lemma down_bd (ha : a ≤ n) (hi : i < n+1) (ne : i ≠ a) : down a i < n := by unfold down; split <;> omega
lemma up_down (ne : i ≠ a) : up a (down a i) = i := by
  unfold down up; split <;> (try split) <;> omega
lemma down_up (a i : ℕ) : down a (up a i) = i := by
  unfold down up; split <;> (try split) <;> omega
structure Ins (a v : ℕ) (p : P n) (q : P (n+1)) : Prop where
  ab : a ≤ n
  vb : v ≤ n
  fresh : atN q a = v
  old : ∀ i, i < n → atN q (up a i) = up v (atN p i)
theorem makeIns (aN : a ≤ n) (vN : v ≤ n) (p : P n) : ∃ q, Ins a v p q := by
  let f (i : ℕ) := if i = a then v else up v (atN p (down a i))
  have hb : ∀ i, i < n+1 → f i < n+1 := by
    intro i hi
    unfold f; split
    · omega
    · rename_i ne; exact up_bd _ (bound _ (down_bd aN hi ne))
  obtain ⟨q,hq⟩ := realize f hb (by
    intro i j hi hj eq
    unfold f at eq
    split at eq <;> split at eq
    · omega
    · exact False.elim (up_ne _ _ eq.symm)
    · exact False.elim (up_ne _ _ eq)
    · rename_i ni nj
      have h := inj p (down_bd aN hi ni) (down_bd aN hj nj) ((up_mono v).injective eq)
      exact (up_down ni).symm.trans ((congrArg (up a) h).trans (up_down nj)))
  refine ⟨q,aN,vN,by rw [hq _ (by omega)]; simp [f],?_⟩
  intro i hi
  rw [hq _ (up_bd _ hi)]
  simp only [f,if_neg (up_ne _ _),down_up]
theorem removeIns (aN : a ≤ n) (vN : v ≤ n) (hit : atN q a = v) : ∃ p, Ins a v p q := by
  let f (i : ℕ) := down v (atN q (up a i))
  have ne : ∀ i, i < n → atN q (up a i) ≠ v :=
    fun i hi eq => up_ne _ _ (inj q (up_bd a hi) (by omega) (eq.trans hit.symm))
  have hb : ∀ i, i < n → f i < n := fun i hi => down_bd vN (bound q (up_bd a hi)) (ne i hi)
  obtain ⟨p,hp⟩ := realize f hb (by
    intro i j hi hj eq
    apply (up_mono a).injective
    apply inj q (up_bd a hi) (up_bd a hj)
    have h := congrArg (up v) eq
    unfold f at h
    rwa [up_down (ne i hi),up_down (ne j hj)] at h)
  refine ⟨p,aN,vN,hit,?_⟩
  intro i hi
  rw [hp _ hi]; exact (up_down (ne i hi)).symm
lemma Ins.unique (h : Ins a v p q) {q' : P (n+1)} (h' : Ins a v p q') : q = q' := by
  apply extP
  intro i hi
  by_cases e : i = a
  · subst i; exact h.fresh.trans h'.fresh.symm
  · have r := (h.old _ (down_bd h.ab hi e)).trans (h'.old _ (down_bd h.ab hi e)).symm
    rwa [up_down e] at r
lemma Ins.uniqueOld (h : Ins a v p q) {p' : P n} (h' : Ins a v p' q) : p = p' := by
  apply extP
  intro i hi
  exact (up_mono v).injective ((h.old i hi).symm.trans (h'.old i hi))
theorem countIns (aN : a ≤ n) (vN : v ≤ n)
    (A : P n → Prop) (B : P (n+1) → Prop) (hit : ∀ q, B q → atN q a = v)
    (eq : ∀ p q, Ins a v p q → (A p ↔ B q)) :
    Nat.card {p // A p} = Nat.card {q // B q} := by
  let f : {p // A p} → {q // B q} := fun p =>
    ⟨(makeIns aN vN p.val).choose, (eq _ _ (makeIns aN vN p.val).choose_spec).mp p.property⟩
  have spec : ∀ p, Ins a v p.val (f p).val := fun p => (makeIns aN vN p.val).choose_spec
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)
  · intro p p' e
    have h := spec p'
    rw [← e] at h
    exact Subtype.ext ((spec p).uniqueOld h)
  · intro q
    obtain ⟨p,hp⟩ := removeIns aN vN (hit _ q.property)
    let x : {p // A p} := ⟨p,(eq _ _ hp).mpr q.property⟩
    exact ⟨x,Subtype.ext ((spec x).unique hp)⟩
theorem Ins.select (h : Ins a v p q) :
    Valid p ↔ Clean (values q) (fun i => i.val ≠ a) := by
  let e : Fin n → Fin (n+1) := fun i => ⟨up a i.val,up_bd a i.isLt⟩
  have mono : StrictMono e := fun _ _ ij => up_mono a ij
  have sel : Selection q (fun i => i.val ≠ a) p (OrderEmbedding.ofStrictMono e mono) := by
    constructor
    · intro i
      change i.val ≠ a ↔ ∃ j, e j = i
      constructor
      · intro ne
        exact ⟨⟨down a i.val,down_bd h.ab i.isLt ne⟩,Fin.ext (up_down ne)⟩
      · rintro ⟨j,rfl⟩; exact up_ne _ _
    · intro i j
      have he : ∀ i : Fin n, (q (e i)).val = up v (p i).val := by
        intro r
        rw [← readFin,← readFin p]
        exact h.old r.val r.isLt
      change (p i).val < (p j).val ↔ (q (e i)).val < (q (e j)).val
      rw [he,he]; exact (up_mono v).lt_iff_lt.symm
  exact sel.clean
lemma Ins.front (h : Ins 0 0 p q) (hi : i < n) : atN q (i+1) = atN p i + 1 := by
  simpa [up] using h.old i hi
lemma Ins.last (h : Ins n v p q) (hi : i < n) : atN q i = up v (atN p i) := by
  have e := h.old i hi
  rwa [show up n i = i by simp [up,hi]] at e
theorem Ins.validFront (h : Ins 0 0 p q) : Valid p ↔ Valid q := by
  rw [h.select]
  unfold Valid
  rw [official]
  refine ⟨?_,fun ok => ok.restrict fun _ _ => trivial⟩
  intro c
  have hi : ∀ a b, values q b < values q a → a.val ≠ 0 := by
    intro a b lt e
    have ha : values q a = 0 := (readFin q a).symm.trans (e ▸ h.fresh)
    omega
  constructor
  · intro a b c' d ab bc cd ba ad dc _ _ _ _
    exact c.four a b c' d ab bc cd ba ad dc (hi a b ba) (by omega) (by omega) (by omega)
  · intro a b c' d e f ab bc cd de ef bd df fa ac ce _ _ _ _ _ _
    exact c.six a b c' d e f ab bc cd de ef bd df fa ac ce
      (hi a b (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega)
theorem Ins.validEnd (h : Ins n v p q) (hv : v ≤ 1 ∨ v = n) : Valid p ↔ Valid q := by
  rw [h.select]
  unfold Valid
  rw [official]
  refine ⟨?_,fun ok => ok.restrict fun _ _ => trivial⟩
  intro c
  have tip : ∀ d, d.val = n → values q d = v := by
    intro d dn
    unfold values
    rw [← readFin,dn,h.fresh]
  have bd : ∀ d, values q d < n+1 := fun d => (q d).isLt
  constructor
  · intro a b c' d ab bc cd ba ad dc _ _ _ _
    have ne : d.val ≠ n := by
      intro e
      have := tip d e
      have := bd c'
      omega
    exact c.four a b c' d ab bc cd ba ad dc (by omega) (by omega) (by omega) ne
  · intro a b c' d e f ab bc cd de ef b1 df fa ac ce _ _ _ _ _ _
    have ne : f.val ≠ n := by
      intro e'
      have := tip f e'
      have := bd a
      omega
    exact c.six a b c' d e f ab bc cd de ef b1 df fa ac ce
      (by omega) (by omega) (by omega) (by omega) (by omega) ne
lemma count_cases {α : Type} [Fintype α] (A B : α → Prop) :
    Nat.card {x // A x} = Nat.card {x // A x ∧ B x} + Nat.card {x // A x ∧ ¬ B x} := by
  classical
  have count : ∀ P : α → Prop, Nat.card {x // P x} = ∑ x, if P x then (1 : ℕ) else 0 := by
    intro P
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.sum_boole,Nat.cast_id]
  rw [count,count,count,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases b : B i <;> simp [b]
def Plain (q : P n) (l k : ℕ) : Prop :=
  Init q l ∧ (∃ a, a ≤ k ∧ atN q (l+a) = l+k) ∧
  LastWindow false (Window q l (k+1)) ∧ Valid q
lemma plain_iff {l k : ℕ} {w : P (l+k+1)} :
    T w (LastWindow false) ↔ Plain w l k :=
  ⟨fun ⟨⟨a,b⟩,c,d⟩ => ⟨a,b,c,d⟩,fun ⟨a,b,c,d⟩ => ⟨⟨a,b⟩,c,d⟩⟩
lemma plain_card (l k : ℕ) : tCount l k false = Nat.card {w : P (l+k+1) // Plain w l k} :=
  Nat.card_congr (Equiv.subtypeEquivRight (fun _ => plain_iff))
lemma Ins.plain {l k : ℕ} (h : Ins 0 0 p q) (sz : n = l+k+1) :
    Plain p l k ↔ Plain q (l+1) k := by
  have trans : ∀ i, i ≤ k → atN q (l+1+i) = atN p (l+i)+1 := by
    intro i ik
    rw [show l+1+i = l+i+1 by omega,h.front (by omega)]
  have inc : Init p l ↔ Init q (l+1) := by
    constructor
    · intro c i j ij jl
      cases j with
      | zero => omega
      | succ j =>
        rw [h.front (by omega)]
        cases i with
        | zero => rw [h.fresh]; omega
        | succ i =>
          rw [h.front (by omega)]
          exact Nat.succ_lt_succ (c i j (by omega) (by omega))
    · intro c i j ij jl
      have e := c (i+1) (j+1) (by omega) (by omega)
      rw [h.front (by omega),h.front (by omega)] at e
      omega
  have hit : (∃ a, a ≤ k ∧ atN p (l+a) = l+k) ↔
      ∃ a, a ≤ k ∧ atN q (l+1+a) = l+1+k := by
    refine exists_congr fun i => and_congr_right fun ik => ?_
    rw [trans i ik]; omega
  have win : LastWindow false (Window p l (k+1)) ↔ LastWindow false (Window q (l+1) (k+1)) := by
    simp only [LastWindow, Window, Bool.false_eq_true, false_implies, and_true]
    refine forall_congr' fun i => imp_congr_right fun _ => not_congr ?_
    refine forall_congr' fun u => forall_congr' fun v =>
      imp_congr_right fun _ => imp_congr_right fun _ => ?_
    rw [trans v.val (by omega),trans u.val (by omega)]; omega
  unfold Plain
  rw [inc,hit,win,h.validFront]
lemma t_succ {l k : ℕ} {p : P (l+1+k+1)} :
    T p (LastWindow true) ↔ Plain p (l+1) k ∧ atN p 0 ≠ 0 := by
  constructor
  · rintro ⟨v,⟨atom,zero⟩,valid⟩
    obtain ⟨i,hi⟩ := zero rfl
    refine ⟨⟨v.ord,v.hit,⟨atom,by simp⟩,valid⟩,?_⟩
    intro e
    have := inj p (show l+1+i.val < l+1+k+1 by omega)
      (show 0 < l+1+k+1 by omega) (hi.trans e.symm)
    omega
  · rintro ⟨⟨ord,hit,⟨atom,_⟩,valid⟩,ne⟩
    refine ⟨⟨ord,hit⟩,⟨atom,?_⟩,valid⟩
    intro _
    obtain ⟨i,inn,hi⟩ := onto p (show 0 < l+1+k+1 by omega)
    have pos : 0 < i := Nat.pos_of_ne_zero (by intro e; subst i; contradiction)
    have big : l+1 ≤ i := by
      by_contra v
      have := ord 0 i pos (by omega)
      omega
    exact ⟨⟨i-(l+1),by omega⟩,by simpa only [Window,Nat.add_sub_of_le big] using hi⟩
theorem t_zero (k : ℕ) : tCount 0 k false = tCount 0 k true := by
  refine Nat.card_congr (Equiv.subtypeEquivRight (fun p => ?_))
  constructor
  · rintro ⟨v,⟨atom,_⟩,valid⟩
    obtain ⟨i,inn,hi⟩ := onto p (show 0 < 0+k+1 by omega)
    exact ⟨v,⟨atom,fun _ => ⟨⟨i,by omega⟩,by simpa only [Window,zero_add] using hi⟩⟩,valid⟩
  · exact fun ⟨v,⟨atom,_⟩,valid⟩ => ⟨v,⟨atom,by simp⟩,valid⟩
theorem removeMinimum (l k : ℕ) :
    tCount (l+1) k false = tCount (l+1) k true + tCount l k false := by
  have keep : tCount (l+1) k true =
      Nat.card {p : P (l+1+k+1) // Plain p (l+1) k ∧ atN p 0 ≠ 0} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun _ => t_succ))
  rw [plain_card,keep,plain_card, count_cases (fun p : P (l+1+k+1) => Plain p (l+1) k)
      (fun p => atN p 0 = 0),add_comm]
  apply congrArg (fun a => _ + a)
  rw [show l+1+k+1 = l+k+1+1 by omega]
  symm
  apply countIns (Nat.zero_le _) (Nat.zero_le _) _ _ (fun _ h => h.2)
  intro p q h
  exact (h.plain rfl).trans (and_iff_left h.fresh).symm
end LastCode
namespace LastCode
open SkewGluing
variable {n b l r : ℕ} {p : P n} {q : P (n+1)}
noncomputable def allCount (n : ℕ) := Nat.card {p : P n // Valid p}
lemma slot_zero {m : ℕ} (h : m < b) :
    (slots p (m+1) b).card = 0 ↔ m+1 = b := by
  rw [Finset.card_eq_zero]
  constructor
  · intro e
    by_contra ne
    have a : m+1 ∈ slots p (m+1) b :=
      in_slots.mpr ⟨le_rfl,by omega,fun i _ i1 i2 _ _ => by omega⟩
    simp [e] at a
  · intro e
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨_,_,_⟩ := in_slots.mp hi
    omega
lemma k_lt {x : P (b+1)} (h : K x l r) : l < b := by
  obtain ⟨_,⟨m,mb,peak,above,_⟩,_⟩ := h
  have := above m le_rfl mb
  unfold Peak at peak
  omega
lemma k_vanish (h : b ≤ l) : kCount b l r = 0 := by
  have : IsEmpty {x : P (b+1) // K x l r} := ⟨fun x => (Nat.not_lt.mpr h) (k_lt x.property)⟩
  unfold kCount; simp
lemma Ins.slotsEnd (h : Ins n 0 p q) (a : ℕ) : slots q a n = slots p a n := by
  ext i
  rw [in_slots,in_slots]
  unfold Cut
  refine and_congr_right fun _ => and_congr_right fun upper =>
    forall_congr' fun u => forall_congr' fun w => imp_congr_right fun _ =>
    imp_congr_right fun ui => imp_congr_right fun _ => imp_congr_right fun wn => ?_
  rw [h.last wn,h.last (by omega)]
  exact (up_mono 0).lt_iff_lt
theorem k_zero (n r : ℕ) : kCount n 0 r = cCount n r false := by
  symm
  apply countIns le_rfl (Nat.zero_le _) _ _ (fun _ h => h.1.tip)
  intro p q h
  have raised : ∀ i, i < n → atN q i = atN p i + 1 := fun i hi => by
    rw [h.last hi]; simp [up]
  have left : Left q 0 := by
    refine ⟨h.fresh,fun i j _ jb _ low => ?_⟩
    rw [raised j jb] at low
    omega
  have v := h.validEnd (Or.inl (by omega))
  constructor
  · rintro ⟨valid,m,⟨mn,peak⟩,size,_⟩
    refine ⟨left,⟨m,mn,⟨by omega,?_⟩,?_,?_⟩,v.mp valid⟩
    · rw [raised m mn,peak]
    · intro i _ ibn; rw [raised i ibn]; omega
    · rw [h.slotsEnd,size]
  · rintro ⟨_,⟨m,mn,⟨_,peak⟩,_,size⟩,valid⟩
    rw [raised m mn] at peak
    rw [h.slotsEnd] at size
    exact ⟨v.mpr valid,m,⟨mn,by omega⟩,size,by simp [MinTest]⟩
theorem c_zero (n : ℕ) : cCount (n+1) 0 false = allCount n := by
  symm
  apply countIns le_rfl le_rfl
  · rintro q ⟨_,m,⟨mb,p⟩,size,_⟩
    have := (slot_zero mb).mp size
    have : m = n := by omega
    subst m
    omega
  intro p q h
  have v := h.validEnd (Or.inr rfl)
  exact ⟨fun a => ⟨v.mp a,n,⟨by omega,by rw [h.fresh]⟩,
    (slot_zero (by omega)).mpr rfl,by simp [MinTest]⟩,fun a => v.mpr a.1⟩
theorem k_one (n : ℕ) : kCount (n+1+1) 1 0 = allCount (n+1) := by
  rw [← c_zero]
  symm
  apply countIns le_rfl (show 1 ≤ n+1+1 by omega) _ _ (fun _ h => h.1.tip)
  intro p q h
  have v := h.validEnd (Or.inl le_rfl)
  have peak : ∀ m, m < n+1+1 → (Peak p m ↔ Peak q m) := by
    intro m mb
    unfold Peak
    rw [h.last mb]
    unfold up
    split <;> omega
  constructor
  · rintro ⟨valid,m,pk,size,_⟩
    have mb := pk.1
    have e := (slot_zero mb).mp size
    have pk' := (peak m mb).mp pk
    refine ⟨⟨h.fresh,?_⟩,⟨m,mb,pk',?_,(slot_zero mb).mpr e⟩,v.mp valid⟩
    · intro i j ij jb il jl
      have a := inj q (show i < n+1+1+1 by omega) (show j < n+1+1+1 by omega)
      have u := inj q (show i < n+1+1+1 by omega) (show n+1+1 < n+1+1+1 by omega)
      have w := inj q (show j < n+1+1+1 by omega) (show n+1+1 < n+1+1+1 by omega)
      have t := h.fresh
      omega
    · intro i mi ib
      have : i = m := by omega
      subst i; unfold Peak at pk'; omega
  · rintro ⟨_,⟨m,mb,pk,_,size⟩,valid⟩
    exact ⟨v.mpr valid,m,(peak m mb).mpr pk,
      (slot_zero mb).mpr ((slot_zero mb).mp size),by simp [MinTest]⟩
lemma slot_bound {m : ℕ} (p : P (n+1)) :
    (slots p (m+1) (n+1)).card ≤ n := by
  have ss : slots p (m+1) (n+1) ⊆ (Finset.range (n+1)).erase 0 := by
    intro i hi
    obtain ⟨mi,ib,_⟩ := in_slots.mp hi
    exact Finset.mem_erase.mpr ⟨by omega,Finset.mem_range.mpr ib⟩
  simpa [Finset.card_erase_of_mem] using Finset.card_le_card ss
theorem total_count {N : ℕ} (hn : n ≤ N) :
    allCount (n+1) = ∑ j ∈ Finset.range (N+1), cCount (n+1) j false := by
  apply count_partition Valid (fun j p => Class p j false)
  · intro p
    constructor
    · intro v
      obtain ⟨m,mn,eq⟩ := onto p (show n < n+1 by omega)
      exact ⟨_,Nat.lt_succ_of_le ((slot_bound (m:=m) p).trans hn),v,m,
        ⟨mn,by omega⟩,rfl,by simp [MinTest]⟩
    · rintro ⟨_,_,h⟩; exact h.1
  · rintro p i j ⟨_,m,⟨mb,h⟩,a,_⟩ ⟨_,l,⟨lb,g⟩,b,_⟩
    have := inj p mb lb (by omega)
    subst l; omega
theorem all_empty : allCount 0 = 1 := by
  have u : Subsingleton (P 0) := ⟨fun p q => extP (fun i hi => by omega)⟩
  have v : Valid (Equiv.refl (Fin 0)) := by
    rw [Valid,official]
    constructor <;> intro a <;> exact Fin.elim0 a
  have w : Nonempty {p : P 0 // Valid p} := ⟨_, v⟩
  unfold allCount
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,w⟩
end LastCode
noncomputable section
namespace LastCode
open SkewRecurrences PowerSeries
def KS (j l : ℕ) : S := mk fun i => (kCount (l+1+i) l j : ℤ)
def CS (flag : Bool) (j : ℕ) : S := mk fun i => (cCount (i+1) j flag : ℤ)
def BS : ℕ → S
  | 0 => 1
  | j+1 => CS true (j+1)
def TS (flag : Bool) (l : ℕ) : S :=
  mk fun i => if l < i then (tCount l (i-(l+1)) flag : ℤ) else 0
def FS : S := mk fun i => (allCount i : ℤ)
def HS : S := mk fun i => (allCount (i+1) : ℤ)
lemma ts_zero (flag : Bool) (l : ℕ) : coeff 0 (TS flag l) = 0 := by
  simp [TS]
lemma ks_zero (j : ℕ) : KS j 0 = CS false j := by
  ext i
  simp only [KS,CS,coeff_mk,k_zero,zero_add,add_comm 1 i]
lemma step_of_coeff {w f : ℕ → S} {b : S}
    (h : ∀ N i : ℕ, i ≤ N → coeff i b =
       ∑ l ∈ Finset.range (N+1), coeff i (w l * f l)) : Step w f b := by
  intro N
  have d : X^(N+1) ∣ b - ∑ l ∈ Finset.range (N+1), w l * f l := by
    rw [X_pow_dvd_iff]
    intro i hi
    rw [map_sub,map_sum,h N i (by omega),sub_self]
  obtain ⟨e,eq⟩ := d
  exact ⟨e,sub_eq_iff_eq_add'.mp eq⟩
lemma mul_reindex (j l i : ℕ) (flag : Bool) :
    coeff i (TS flag l * KS j l) =
      ∑ b ∈ Finset.range (i+1), (kCount b l j : ℤ) * tCount l (i-b) flag := by
  rw [mul_comm,coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
       (fun a b => coeff a (KS j l) * coeff b (TS flag l))]
  simp only [KS, TS, coeff_mk]
  by_cases hi : i ≤ l
  · rw [Finset.sum_eq_zero (s := Finset.range (i+1)),Finset.sum_eq_zero]
    · intro b hb
      rw [k_vanish (show b ≤ l by have := Finset.mem_range.mp hb; omega)]
      simp
    · intro a _
      rw [if_neg (by omega), mul_zero]
  let G := fun b => (kCount b l j : ℤ) * tCount l (i-b) flag
  have split := Finset.sum_range_add G (l+1) (i-l)
  have init : ∑ b ∈ Finset.range (l+1), G b = 0 := by
    refine Finset.sum_eq_zero fun b hb => ?_
    unfold G
    rw [k_vanish (show b ≤ l by have := Finset.mem_range.mp hb; omega)]
    simp
  rw [show l+1+(i-l) = i+1 by omega,init,zero_add] at split
  refine Eq.trans ?_ split.symm
  have sub : Finset.range (i-l) ⊆ Finset.range (i+1) := Finset.range_mono (by omega)
  rw [← Finset.sum_subset sub]
  · refine Finset.sum_congr rfl fun a ha => ?_
    have := Finset.mem_range.mp ha
    unfold G
    rw [if_pos (by omega),show i-a-(l+1) = i-(l+1+a) by omega]
  · intro a _ ha
    simp only [Finset.mem_range,not_lt] at ha
    rw [if_neg (by omega),mul_zero]
theorem last_step (j : ℕ) (flag : Bool) :
    Step (TS flag) (KS j) (CS flag (j+1)) := by
  apply step_of_coeff
  intro N i hi
  simp only [CS,coeff_mk,lastRecurrence,Nat.cast_sum,Nat.cast_mul,mul_reindex]
  rw [Finset.sum_comm (s := Finset.range (N+1))]
  refine Finset.sum_congr rfl fun b hb => ?_
  have := Finset.mem_range.mp hb
  simp only [show i+1-(b+1) = i-b by omega]
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro l _ hl
  simp only [Finset.mem_range,not_lt] at hl
  rw [k_vanish hl]; simp
theorem last_K (j : ℕ) : Step (TS false) (KS j) (KS (j+1) 0) := by
  rw [ks_zero]; exact last_step j false
theorem total_step : Step (fun _ => 1) (fun j => KS j 0) HS := by
  apply step_of_coeff
  intro N i hi
  simp only [HS,one_mul,ks_zero,CS,coeff_mk,total_count hi,Nat.cast_sum]
lemma shift_zero (p : S) : coeff 0 (X*p) = 0 := by
  simp
lemma shift_succ (p : S) (i : ℕ) : coeff (i+1) (X*p) = coeff i p := by
  simp
theorem borders : KS 0 0 = FS ∧ KS 0 1 = HS ∧ FS = 1 + X * HS ∧ BS 0 = 1 := by
  refine ⟨?_,?_,?_,rfl⟩
  · rw [ks_zero]
    ext i
    simp [CS,FS,c_zero]
  · ext i
    simp only [KS,HS,coeff_mk,show 1+1+i = i+1+1 by omega,k_one]
  · ext i
    rw [map_add]
    cases i with
    | zero => simp [FS,shift_zero,all_empty]
    | succ i => rw [shift_succ]; simp [FS,HS]
end LastCode
end
noncomputable section
namespace LastCode
open PowerSeries SkewRecurrences
lemma ts_base : TS false 0 = TS true 0 := by
  ext i; simp only [TS,coeff_mk,t_zero]
theorem ts_remove (l : ℕ) : TS false (l+1) - TS true (l+1) = X * TS false l := by
  ext i
  rw [map_sub]
  cases i with
  | zero => rw [ts_zero,ts_zero,shift_zero,sub_zero]
  | succ i =>
    rw [shift_succ]
    simp only [TS,coeff_mk,Nat.succ_lt_succ_iff,Nat.succ_sub_succ_eq_sub]
    split
    · rw [removeMinimum,Nat.cast_add,add_sub_cancel_left]
    · rw [sub_zero]
lemma diff_sum (j n : ℕ) :
    (∑ l ∈ Finset.range (n+1+1), TS false l * KS j l) -
    (∑ l ∈ Finset.range (n+1+1), TS true l * KS j l) =
     X * ∑ i ∈ Finset.range (n+1), TS false i * KS j (i+1) := by
  rw [← Finset.sum_sub_distrib,Finset.sum_range_succ',ts_base,sub_self,add_zero,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_mul,ts_remove,mul_assoc]
theorem remove_step (j : ℕ) : ∃ d, Step (TS false) (fun i => KS j (i+1)) d ∧
    BS (j+1) = KS (j+1) 0 - X * d := by
  have eq : ∀ n : ℕ, ∃ e : S, KS (j+1) 0 - BS (j+1) =
      X * ((∑ i ∈ Finset.range (n+1), TS false i * KS j (i+1)) + X^(n+1)*e) := by
    intro n
    obtain ⟨a,ha⟩ := last_K j (n+1)
    obtain ⟨b,hb⟩ := last_step j true (n+1)
    refine ⟨a-b,?_⟩
    rw [ha,BS,hb,add_sub_add_comm,diff_sum,← mul_sub,pow_succ]
    ring
  obtain ⟨a,e⟩ := eq 0
  refine ⟨(∑ i ∈ Finset.range (0+1), TS false i * KS j (i+1)) + X^(0+1)*a,?_,?_⟩
  swap
  · rw [← e,sub_sub_cancel]
  intro n
  obtain ⟨d,hd⟩ := eq n
  refine ⟨d,?_⟩
  apply PowerSeries.ext
  intro i
  have c := congrArg (coeff (i+1)) (e.symm.trans hd)
  rwa [shift_succ,shift_succ] at c
def FirstLow : Prop := ∃ L : ℕ → S, (∀ i, coeff 0 (L i) = 0) ∧
  ∀ j l, Step L (fun t => KS (j+t) l) (KS j (l+1) - KS j l)
theorem separate (first : FirstLow) :
    ∃ Y Z : S, HS * Y = HS - FS ∧ FS * Z = HS ∧
      (∀ j l, KS j l = FS * Y^j * Z^l) ∧ (∀ j, BS j = Y^j) := by
  obtain ⟨L,hl,h⟩ := first
  exact factorization KS (TS false) L BS FS HS (ts_zero false) hl last_K h total_step borders remove_step
end LastCode
end
namespace LastCode
open PowerSeries
open OMA.S_oeis_a022558 (AvoidsPattern)
open SkewSlots (top bot J IsCut)
variable {n j : ℕ} {p : P (n+1)}
lemma at_top (p : P (n+1)) : Peak p (top p).val := by
  refine ⟨(top p).isLt,?_⟩
  simp [readFin,top]
lemma peak_eq {m : ℕ} (h : Peak p m) : m = (top p).val :=
  inj p h.1 (top p).isLt (Nat.succ.inj (h.2.trans (at_top p).2.symm))
lemma is_cut (p : P (n+1)) (i : Fin (n+1)) :
    IsCut p i ↔ Cut p ((top p).val+1) (n+1) i.val := by
  constructor
  · rintro ⟨lt,e⟩
    refine ⟨lt,i.isLt,fun u v tu ui iv vb => ?_⟩
    have h := e ⟨u,by omega⟩ ⟨v,vb⟩ tu ui iv
    simpa only [atN,dif_pos vb,dif_pos (show u < n+1 by omega),Fin.lt_def] using h
  · rintro ⟨lt,_,e⟩
    refine ⟨lt,fun u v tu ui iv => ?_⟩
    have h := e u.val v.val tu ui iv v.isLt
    rwa [readFin,readFin,← Fin.lt_def] at h
theorem slot_J (p : P (n+1)) : (slots p ((top p).val+1) (n+1)).card = J p := by
  let e : SkewSlots.Cut p ≃ ↥(slots p ((top p).val+1) (n+1)) := {
    toFun := fun i => ⟨i.val.val, in_slots.mpr ((is_cut _ _).mp i.property)⟩
    invFun := fun i => ⟨⟨i.val,(in_slots.mp i.property).2.1⟩,
      (is_cut _ _).mpr (in_slots.mp i.property)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  unfold J
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]
lemma class_false : Class p j false ↔ Valid p ∧ J p = j := by
  constructor
  · rintro ⟨v,m,h,c,_⟩
    rw [peak_eq h,slot_J] at c
    exact ⟨v,c⟩
  · exact fun ⟨v,c⟩ => ⟨v,_,at_top p,(slot_J p).trans c,by simp [MinTest]⟩
lemma class_true : Class p j true ↔ Valid p ∧ J p = j ∧ top p < bot p := by
  have zero : atN p (bot p).val = 0 := by simp [readFin,bot]
  constructor
  · rintro ⟨v,m,h,c,z⟩
    obtain ⟨i,mi,ib,e⟩ := z rfl
    rw [peak_eq h,slot_J] at c
    rw [peak_eq h,inj p ib (bot p).isLt (e.trans zero.symm)] at mi
    exact ⟨v,c,mi⟩
  · exact fun ⟨v,c,e⟩ => ⟨v,_,at_top p,(slot_J p).trans c,fun _ =>
      ⟨_,e,(bot p).isLt,zero⟩⟩
lemma only_one (p : P (n+1)) (h : J p = 0) (t : top p ≤ bot p) : n = 0 := by
  have c := (slot_J p).trans h
  have e := (slot_zero (top p).isLt).mp c
  exact (SkewSlots.coincident p).mp (Fin.ext (by omega))
lemma c_B (j : ℕ) : BS j = mk fun n =>
    (Nat.card {p : P (n+1) // Valid p ∧ J p = j ∧ top p ≤ bot p} : ℤ) := by
  ext n
  rw [coeff_mk]
  cases j with
  | succ j =>
    rw [BS,CS,coeff_mk]
    congr 1
    apply Nat.card_congr
    refine Equiv.subtypeEquivRight fun p => ?_
    rw [class_true]
    refine and_congr_right fun _ => and_congr_right fun hj =>
      ⟨le_of_lt,fun le => lt_of_le_of_ne le ?_⟩
    intro e
    have := SkewSlots.zero_of_coincident p e
    omega
  | zero =>
    rw [BS,coeff_one]
    by_cases h : n = 0
    · subst n
      rw [if_pos rfl]
      have c : cCount (0+1) 0 false =
          Nat.card {p : P (0+1) // Valid p ∧ J p = 0 ∧ top p ≤ bot p} := by
        refine Nat.card_congr (Equiv.subtypeEquivRight fun p => ?_)
        rw [class_false,and_iff_left (((SkewSlots.coincident p).mpr rfl).le)]
      rw [← c,c_zero,all_empty, Nat.cast_one]
    · rw [if_neg h]
      have : IsEmpty {p : P (n+1) // Valid p ∧ J p = 0 ∧ top p ≤ bot p} :=
        ⟨fun p => h (only_one _ p.property.2.1 p.property.2.2)⟩
      rw [Nat.card_of_isEmpty,Nat.cast_zero]
def H1Spec : Prop :=
  let C₀ := fun (n : ℕ) (p : Equiv.Perm (Fin n)) =>
    AvoidsPattern p ![2,1,4,3] ∧ AvoidsPattern p ![4,1,5,2,6,3]
  let J := fun (n : ℕ) (p : Equiv.Perm (Fin (n+1))) =>
    Nat.card {i : Fin (n+1) // p.symm (Fin.last n) < i ∧
      ∀ u v, p.symm (Fin.last n) < u → u < i → i ≤ v → p v < p u}
  let A := fun (j : ℕ) => mk fun n =>
    (Nat.card {p : Equiv.Perm (Fin (n+1)) // C₀ _ p ∧ J n p = j} : ℤ)
  let B := fun (j : ℕ) => mk fun n =>
    (Nat.card {p : Equiv.Perm (Fin (n+1)) // C₀ _ p ∧ J n p = j ∧
      p.symm (Fin.last n) ≤ p.symm 0} : ℤ)
  ∀ h : ℕ → ℤ, (∀ n, h n = (Nat.card {p : Equiv.Perm (Fin n) // C₀ n p} : ℤ)) →
    let F := mk h
    let H := mk (fun n => h (n+1))
    ∃ Y : PowerSeries ℤ, H * Y = H - F ∧
      (∀ j, A j = F * Y ^ j) ∧ (∀ j, B j = Y ^ j)
theorem toH1 (first : FirstLow) : H1Spec := by
  obtain ⟨Y,Z,hy,_,k,b⟩ := separate first
  intro h eq
  have he : h = fun n => (allCount n : ℤ) := funext eq
  subst h
  refine ⟨Y,hy,?_,?_⟩
  · intro j
    have a := k j 0
    rw [ks_zero,pow_zero,mul_one] at a
    refine Eq.trans ?_ a
    ext n
    rw [CS,coeff_mk,coeff_mk]
    congr 1
    exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => class_false.symm)
  · intro j
    exact (c_B j).symm.trans (b j)
end LastCode
namespace LastCode
variable {n b a i l r j d : ℕ}
lemma Ins.slot_shift {p : P (b+1)} {q : P (b+1+1)} (h : Ins 0 0 p q) (m : ℕ) :
    (slots p (m+1) b).card = (slots q (m+1+1) (b+1)).card := by
  have iff : ∀ i, i ∈ slots p (m+1) b ↔ i+1 ∈ slots q (m+1+1) (b+1) := by
    intro i
    rw [in_slots,in_slots]
    constructor
    · rintro ⟨mi,ib,s⟩
      refine ⟨by omega,by omega,?_⟩
      intro u v um ui iv vb
      cases u with
      | zero => omega
      | succ u =>
        cases v with
        | zero => omega
        | succ v =>
          rw [h.front (by omega),h.front (by omega)]
          exact Nat.succ_lt_succ (s u v (by omega) (by omega) (by omega) (by omega))
    · rintro ⟨mi,ib,s⟩
      refine ⟨by omega,by omega,?_⟩
      intro u v mu ui iv vb
      have e := s (u+1) (v+1) (by omega) (by omega) (by omega) (by omega)
      rw [h.front (by omega),h.front (by omega)] at e
      omega
  refine Finset.card_bij (fun i _ => i+1) (fun i hi => (iff i).mp hi)
    (fun i _ j _ eq => by omega) ?_
  intro i hi
  cases i with
  | zero => have := (in_slots.mp hi).1; omega
  | succ i => exact ⟨i,(iff i).mpr hi,rfl⟩
lemma Ins.k_front {p : P (b+1)} {q : P (b+1+1)} (h : Ins 0 0 p q) :
    K p l j ↔ K q (l+1) j := by
  have ord : Left p l ↔ Left q (l+1) := by
    constructor
    · rintro ⟨tip,inc⟩
      refine ⟨by rw [h.front (by omega),tip],?_⟩
      intro u v uv vb ul vl
      cases v with
      | zero => omega
      | succ v =>
        rw [h.front (by omega)] at vl ⊢
        cases u with
        | zero => rw [h.fresh]; omega
        | succ u =>
          rw [h.front (by omega)] at ul ⊢
          exact Nat.succ_lt_succ (inc u v (by omega) (by omega) (by omega) (by omega))
    · rintro ⟨tip,inc⟩
      rw [h.front (by omega)] at tip
      refine ⟨by omega,?_⟩
      intro u v uv vb ul vl
      have e := inc (u+1) (v+1) (by omega) (by omega)
        (by rw [h.front (by omega)]; omega) (by rw [h.front (by omega)]; omega)
      rw [h.front (by omega),h.front (by omega)] at e
      omega
  unfold K
  rw [ord,h.validFront]
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  constructor
  · rintro ⟨m,mb,⟨_,peak⟩,above,size⟩
    refine ⟨m+1,by omega,⟨by omega,by rw [h.front (by omega),peak]⟩,?_,(h.slot_shift m).symm.trans size⟩
    intro i mi ib
    cases i with
    | zero => omega
    | succ i =>
      rw [h.front (by omega)]
      exact Nat.succ_lt_succ (above i (by omega) (by omega))
  · rintro ⟨m,mb,⟨_,peak⟩,above,size⟩
    cases m with
    | zero => rw [h.fresh] at peak; omega
    | succ m =>
      rw [h.front (by omega)] at peak
      refine ⟨m,by omega,⟨by omega,by omega⟩,?_,(h.slot_shift m).trans size⟩
      intro i mi ib
      have e := above (i+1) (by omega) (by omega)
      rw [h.front (by omega)] at e
      omega
theorem initial_count (b l j : ℕ) :
    Nat.card {q : P (b+1+1) // K q (l+1) j ∧ atN q 0 = 0} = kCount b l j := by
  symm
  apply countIns (Nat.zero_le _) (Nat.zero_le _) _ _ (fun _ h => h.2)
  intro p q h
  exact h.k_front.trans (and_iff_left h.fresh).symm
def Band (p : P (b+1)) (l j d : ℕ) : Prop :=
  K p (l+1) j ∧ ∃ s, 0 < s ∧ s < b ∧ atN p s = 0 ∧
    ∃ a, a < s ∧ atN p a + d = b ∧ ∀ i, i < s → atN p a ≤ atN p i
lemma Band.unique {p : P (b+1)} {e : ℕ} (h : Band p l j d) (g : Band p l j e) : d = e := by
  obtain ⟨_,s,_,sb,z,a,as',ha,ma⟩ := h
  obtain ⟨_,t,_,tb,w,c,ct,hc,mc⟩ := g
  have eq := inj p (show s < b+1 by omega) (show t < b+1 by omega) (z.trans w.symm)
  subst t
  have := ma c ct
  have := mc a as'
  omega
lemma band_iff {p : P (b+1)} (sz : b = l+1+i+1) :
    K p (l+1) j ∧ atN p 0 ≠ 0 ↔ ∃ d, d < i+1 ∧ Band p l j d := by
  constructor
  · rintro ⟨h,ne⟩
    obtain ⟨s,sb,z⟩ := onto p (show 0 < b+1 by omega)
    have tip := h.1.tip
    have pos : 0 < s := Nat.pos_of_ne_zero (fun e => ne (e ▸ z))
    have lt : s < b := by
      by_contra u
      have eq : s = b := by omega
      subst s
      omega
    obtain ⟨a,ha,m⟩ := Finset.exists_min_image (Finset.range s) (atN p)
      ⟨0,Finset.mem_range.mpr pos⟩
    have asi := Finset.mem_range.mp ha
    have big : l+1 < atN p a := by
      by_contra! low
      have := h.1.ord a s asi lt low (by omega)
      omega
    have bd := bound p (show a < b+1 by omega)
    exact ⟨b-atN p a,by omega,h,s,pos,lt,z,a,asi,by omega,
      fun r hr => m r (Finset.mem_range.mpr hr)⟩
  · rintro ⟨_,_,h,s,pos,sb,z,_⟩
    exact ⟨h,fun u => (Nat.ne_of_gt pos) (inj p (by omega) (by omega) (z.trans u.symm))⟩
lemma Band.pos {p : P (b+1)} (h : Band p l j d) : 0 < d := by
  obtain ⟨k,s,_,sb,z,a,asi,ha,_⟩ := h
  obtain ⟨m,_,⟨mb,peak⟩,above,_⟩ := k.2.1
  have sm : s < m := by
    by_contra! u
    have := above s u sb
    omega
  have := inj p (show a < b+1 by omega) mb
  omega
noncomputable def bandCount (i l j d : ℕ) :=
  Nat.card {p : P (l+1+i+1+1) // Band p l j d}
lemma band_nil (i l j : ℕ) : bandCount i l j 0 = 0 := by
  have : IsEmpty {p : P (l+1+i+1+1) // Band p l j 0} :=
    ⟨fun p => (Nat.lt_irrefl 0) p.property.pos⟩
  exact Nat.card_of_isEmpty
theorem first_partition (i l j : ℕ) :
    kCount (l+1+1+i) (l+1) j =
      kCount (l+1+i) l j + ∑ d ∈ Finset.range (i+1), bandCount i l j d := by
  rw [show l+1+1+i=l+1+i+1 by omega]
  unfold kCount
  rw [count_cases _ (fun p => atN p 0 = 0),initial_count]
  apply congrArg (fun x => kCount (l+1+i) l j + x)
  exact count_partition _ (fun d p => Band p l j d) _ (fun _ => band_iff rfl)
    (fun _ _ _ => Band.unique)
theorem k_support {p : P (l+1+i+1)} (h : K p l j) : j ≤ i := by
  obtain ⟨m,mb,⟨_,peak⟩,above,size⟩ := h.2.1
  have sub : (slots p (m+1) (l+1+i)).card ≤ (Finset.range i).card := by
    apply Finset.card_le_card_of_injOn (fun r => atN p r - (l+1))
    · intro r hr
      obtain ⟨mr,rb,_⟩ := in_slots.mp hr
      have lt := above r (by omega) rb
      have ne := inj p (show r < l+1+i+1 by omega) (show m < l+1+i+1 by omega)
      have := bound p (show r < l+1+i+1 by omega)
      change atN p r - (l+1) ∈ Finset.range i
      rw [Finset.mem_range]; omega
    · intro r hr s hs e
      obtain ⟨mr,rb,_⟩ := in_slots.mp hr
      obtain ⟨ms,sb,_⟩ := in_slots.mp hs
      have := above r (by omega) rb
      have := above s (by omega) sb
      change atN p r - (l+1) = atN p s - (l+1) at e
      exact inj p (by omega) (by omega) (by omega)
  rwa [Finset.card_range,size] at sub
end LastCode
noncomputable section
namespace LastCode
open PowerSeries SkewRecurrences
def CoreOK {d : ℕ} (x : P (d+1)) (s : ℕ) : Prop :=
  Valid x ∧ atN x d = d ∧ (∃ i, i < s ∧ atN x i = 0) ∧
    ∀ i k, s ≤ i → i < k → k ≤ d → atN x i < atN x k
def cores (d s : ℕ) := Nat.card {x : P (d+1) // CoreOK x s}
def multiplicity (d s t : ℕ) : ℕ :=
  if d = s then (if t = 0 then 1 else 0) else (t+(d-s-1)).choose (d-s-1)
def weight (d t : ℕ) := ∑ a ∈ Finset.range d, cores d (a+1) * multiplicity d (a+1) t
def LS (t : ℕ) : S := mk fun d => (weight d t : ℤ)
def FiniteFirst : Prop := ∀ i l j d : ℕ, 0 < d → d ≤ i →
  bandCount i l j d =
    ∑ t ∈ Finset.range (i-d+1), weight d t * kCount (l+1+(i-d)) l (j+t)
lemma k_out {l i j : ℕ} (h : i < j) : kCount (l+1+i) l j = 0 := by
  have : IsEmpty {p : P (l+1+i+1) // K p l j} :=
    ⟨fun p => Nat.not_le.mpr h (k_support p.property)⟩
  exact Nat.card_of_isEmpty
lemma finite_band (f : FiniteFirst) (N i l j d : ℕ) (hi : i ≤ N) (hd : d ≤ i) :
    bandCount i l j d =
      ∑ t ∈ Finset.range (N+1), weight d t * kCount (l+1+(i-d)) l (j+t) := by
  by_cases hz : d = 0
  · subst d; simp [weight,band_nil]
  rw [f _ _ _ _ (by omega) hd]
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro t _ ht
  simp only [Finset.mem_range,not_lt] at ht
  rw [k_out (show i-d < j+t by omega),mul_zero]
theorem first_of_finite (f : FiniteFirst) : FirstLow := by
  refine ⟨LS,fun i => by simp [LS,weight],?_⟩
  intro j l
  apply step_of_coeff
  intro N i hi
  rw [map_sub]
  have mul : ∀ t, coeff i (LS t * KS (j+t) l) =
      ∑ d ∈ Finset.range (i+1),
        (weight d t : ℤ) * kCount (l+1+(i-d)) l (j+t) := by
    intro t
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => coeff a (LS t) * coeff b (KS (j+t) l))]
    simp only [LS,KS,coeff_mk]
  simp only [mul]
  simp only [KS,coeff_mk,first_partition,Nat.cast_add,add_sub_cancel_left,Nat.cast_sum]
  rw [Finset.sum_comm (s := Finset.range (N+1))]
  refine Finset.sum_congr rfl fun d hd => ?_
  have := Finset.mem_range.mp hd
  rw [finite_band f N i l j d hi (by omega),Nat.cast_sum]
  simp only [Nat.cast_mul]
theorem H1_of_finite (f : FiniteFirst) : H1Spec := toH1 (first_of_finite f)
end LastCode
end
namespace LastCode
variable {n a b i j : ℕ} {p : P n}
def Stop (p : P n) (a b i : ℕ) := i = b ∨ Cut p a b i
lemma Stop.bounds (h : Stop p a b i) (ab : a ≤ b) : a ≤ i ∧ i ≤ b := by
  rcases h with rfl|⟨_,_,_⟩ <;> omega
lemma Stop.across (h : Stop p a b i) :
    ∀ u v, a ≤ u → u < i → i ≤ v → v < b → atN p v < atN p u := by
  rcases h with rfl|⟨_,_,g⟩
  · intros; omega
  exact g
lemma Stop.right (h : Stop p a b i) (ij : i ≤ j) :
    Cut p i b j ↔ Cut p a b j := by
  rcases h with rfl|⟨ai,ib,g⟩
  · unfold Cut; constructor <;> rintro ⟨_,_,_⟩ <;> omega
  constructor
  · rintro ⟨_,jb,c⟩
    refine ⟨by omega,jb,?_⟩
    intro u v au uj jv vb
    rcases lt_or_ge u i with ui|ui
    · exact g u v au ui (ij.trans jv) vb
    · exact c u v ui uj jv vb
  · rintro ⟨_,jb,c⟩
    exact ⟨ij,jb,fun u v iu uj jv vb => c u v (ai.trans iu) uj jv vb⟩
lemma Stop.sub (h : Stop p a b i) : slots p i b ⊆ slots p a b := by
  intro r hr
  have k := in_slots.mp hr
  exact in_slots.mpr ((h.right k.1).mp k)
lemma Stop.strict (h : Stop p a b i) (g : Stop p a b j) (ij : i < j) :
    (slots p j b).card < (slots p i b).card := by
  have ai : a ≤ i ∧ i < b := by
    rcases h with rfl|⟨_,_,_⟩
    · rcases g with rfl|⟨_,_,_⟩ <;> omega
    omega
  apply Finset.card_lt_card
  constructor
  · intro r hr
    have k := in_slots.mp hr
    exact in_slots.mpr ((h.right (ij.le.trans k.1)).mpr (in_slots.mp (g.sub hr)))
  · intro sub
    have e := sub (show i ∈ slots p i b from
      in_slots.mpr ⟨le_rfl,ai.2,fun u _ _ _ _ _ => by omega⟩)
    have := (in_slots.mp e).1
    omega
lemma Stop.unique (h : Stop p a b i) (g : Stop p a b j)
    (e : (slots p i b).card = (slots p j b).card) : i = j := by
  rcases lt_trichotomy i j with lt|lt|lt
  · have := h.strict g lt; omega
  · exact lt
  · have := g.strict h lt; omega
theorem rankedCut (p : P n) (a b r : ℕ) (le : r ≤ (slots p a b).card) :
    ∃! i, Stop p a b i ∧ (slots p i b).card = r := by
  let U := insert b (slots p a b)
  have mem : ∀ i, i ∈ U ↔ Stop p a b i := by
    intro i; simp only [U,Finset.mem_insert,in_slots,Stop]
  let f := fun i => (slots p i b).card
  have inj : Set.InjOn f U := fun i hi j hj e =>
    ((mem i).mp hi).unique ((mem j).mp hj) e
  have sub : U.image f ⊆ Finset.range ((slots p a b).card + 1) := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card ((mem i).mp hi).sub))
  have out : b ∉ slots p a b := fun h => (Nat.lt_irrefl b) (in_slots.mp h).2.1
  have same : U.image f = Finset.range ((slots p a b).card + 1) := by
    apply Finset.eq_of_subset_of_card_le sub
    rw [Finset.card_image_of_injOn inj,Finset.card_range,Finset.card_insert_of_notMem out]
  obtain ⟨i,hi,e⟩ := Finset.mem_image.mp
    (show r ∈ U.image f by rw [same,Finset.mem_range]; omega)
  refine ⟨i,⟨(mem i).mp hi,e⟩,?_⟩
  exact fun j g => g.1.unique ((mem i).mp hi) (g.2.trans e.symm)
end LastCode
namespace LastCode
open SkewGluing
variable {n i m : ℕ} {p : P n} {q : P (n+1)}
lemma Ins.maxOld (h : Ins i n p q) {r : ℕ} (rn : r < n) :
    atN q (up i r) = atN p r := by
  exact (h.old r rn).trans (if_pos (bound p rn))
lemma Ins.maxLeft (h : Ins i n p q) {r : ℕ} (ri : r < i) :
    atN q r = atN p r := by
  simpa only [up,if_pos ri] using h.maxOld (ri.trans_le h.ab)
lemma Ins.maxRight (h : Ins i n p q) {r : ℕ} (ir : i ≤ r) (rn : r < n) :
    atN q (r+1) = atN p r := by
  simpa only [up,if_neg (not_lt.mpr ir)] using h.maxOld rn
theorem Ins.maxValid (h : Ins i n p q) (peak : Peak p m)
    (cut : Stop p (m+1) n i) : Valid p ↔ Valid q := by
  have ⟨mn,pm⟩ := peak
  have ⟨mi,inn⟩ := cut.bounds mn
  let M : Fin (n+1) := ⟨m,by omega⟩
  have mv : values q M + 1 = n := by
    change (q M).val + 1 = n
    rw [← readFin]
    exact (congrArg Nat.succ (h.maxLeft (show m < i by omega))).trans pm
  have rep : ∀ u v w : Fin (n+1), u < v → v < w → v.val = i →
      values q u < values q w → u < M ∧ M < w ∧ values q w < values q M := by
    intro u v w uv vw vi rise
    have ui : u.val < i := by omega
    have iw : i ≤ w.val - 1 := by omega
    have wn : w.val - 1 < n := by omega
    have eq : values q w = atN p (w.val-1) := by
      rw [← h.maxRight iw wn,show w.val - 1 + 1 = w.val by omega,readFin]
    have lt := bound p wn
    have small : values q w < values q M := by
      have ne := inj p wn mn
      omega
    refine ⟨?_,show m < w.val by omega,small⟩
    have eu : values q u = atN p u.val := (readFin q u).symm.trans (h.maxLeft ui)
    change u.val < m
    by_contra! mu
    have strict : m < u.val := by
      by_contra! le
      have e : u = M := Fin.ext (show u.val = m by omega)
      rw [e] at rise; omega
    have := cut.across _ _ strict ui iw wn
    omega
  rw [h.select]
  unfold Valid
  rw [official]
  refine ⟨?_,fun ok => ok.restrict fun _ _ => trivial⟩
  intro old
  constructor
  · intro a b c d ab bc cd ba ad dc _ _ _ _
    by_cases e : c.val = i
    · obtain ⟨bm,md,dm⟩ := rep b c d bc cd e (ba.trans ad)
      exact old.four a b M d ab bm md ba ad dm (by omega) (by omega)
        (show m ≠ i by omega) (by omega)
    · have lt : values q c < n := by
        have ne := inj q c.isLt (show i < n+1 by omega)
        rw [readFin,h.fresh] at ne
        unfold values; omega
      have away : ∀ z : Fin (n+1), values q z < n → z.val ≠ i := by
        intro z l eq
        have ce : values q z = n := (readFin q z).symm.trans (eq ▸ h.fresh)
        omega
      exact old.four a b c d ab bc cd ba ad dc (away a (by omega))
        (away b (by omega)) e (away d (by omega))
  · intro a b c d e f ab bc cd de ef bd df fa ac ce _ _ _ _ _ _
    by_cases z : e.val = i
    · obtain ⟨dm,mf,fm⟩ := rep d e f de ef z df
      have lt : values q c < values q M := by
        have eq : values q e = n := (readFin q e).symm.trans (z ▸ h.fresh)
        have ne := inj q c.isLt M.isLt
        rw [readFin,readFin] at ne
        have : c.val < M.val := by omega
        unfold values at *
        omega
      exact old.six a b c d M f ab bc cd dm mf bd df fa ac lt (by omega) (by omega)
        (by omega) (by omega) (show m ≠ i by omega) (by omega)
    · have lt : values q e < n := by
        have ne := inj q e.isLt (show i < n+1 by omega)
        rw [readFin,h.fresh] at ne
        unfold values; omega
      have away : ∀ w : Fin (n+1), values q w < n → w.val ≠ i := by
        intro w l eq
        have ce' : values q w = n := (readFin q w).symm.trans (eq ▸ h.fresh)
        omega
      exact old.six a b c d e f ab bc cd de ef bd df fa ac ce (away a (by omega))
        (away b (by omega)) (away c (by omega)) (away d (by omega)) z (away f (by omega))
lemma Ins.maxSize (h : Ins i n p q) :
    (slots q (i+1) (n+1)).card = (slots p i n).card := by
  have iff : ∀ t, t ∈ slots p i n ↔ t+1 ∈ slots q (i+1) (n+1) := by
    intro t
    rw [in_slots,in_slots]
    constructor
    · rintro ⟨it,tn,s⟩
      refine ⟨by omega,by omega,?_⟩
      intro u v iu ut tv vn
      cases u with
      | zero => omega
      | succ u =>
        cases v with
        | zero => omega
        | succ v =>
          rw [h.maxRight (by omega) (by omega),h.maxRight (by omega) (by omega)]
          exact s u v (by omega) (by omega) (by omega) (by omega)
    · rintro ⟨it,tn,s⟩
      refine ⟨by omega,by omega,?_⟩
      intro u v iu ut tv vn
      have e := s (u+1) (v+1) (by omega) (by omega) (by omega) (by omega)
      rwa [h.maxRight (by omega) (by omega),h.maxRight (by omega) (by omega)] at e
  symm
  refine Finset.card_bij (fun t _ => t+1) (fun t ht => (iff t).mp ht)
    (fun t _ j _ eq => by omega) ?_
  intro t ht
  cases t with
  | zero => have := (in_slots.mp ht).1; omega
  | succ t => exact ⟨t,(iff t).mpr ht,rfl⟩
theorem insertRank (pk : Peak p m) (ok : Valid p)
    (r : ℕ) (hr : r ≤ (slots p (m+1) n).card) :
    ∃! q : P (n+1), Valid q ∧ ∃ i, Stop p (m+1) n i ∧ Ins i n p q ∧
      Peak q i ∧ (slots q (i+1) (n+1)).card = r := by
  obtain ⟨a,⟨cut,e⟩,uniq⟩ := rankedCut p _ _ r hr
  have an := (cut.bounds pk.1).2
  obtain ⟨q,h⟩ := makeIns an le_rfl p
  refine ⟨q,⟨(h.maxValid pk cut).mp ok,a,cut,h,⟨by omega,by rw [h.fresh]⟩,
    h.maxSize.trans e⟩,?_⟩
  rintro w ⟨_,i,c,g,_,u⟩
  have := uniq i ⟨c,g.maxSize.symm.trans u⟩
  subst i
  exact g.unique h
end LastCode
namespace LastCode
variable {n b B l j i m : ℕ} {p : P (b+1)} {q : P (b+1+1)}
def Asc (x : P n) (B : ℕ) : Prop :=
  ∀ u v, u < v → v < n → B ≤ atN x u → B ≤ atN x v → atN x u < atN x v
def Gaps (x : P n) (B : ℕ) : Prop :=
  ∀ u v w z, u < v → v < w → w < z → z < n →
    B ≤ atN x u → atN x v < B → B ≤ atN x w → atN x z < B → atN x z < atN x v
def Early (x : P (b+1)) (B l : ℕ) : Prop :=
  ∀ u v, u ≤ v → v < b → B ≤ atN x u → l < atN x v
structure Marked (x : P (b+1)) (B l : ℕ) : Prop where
  left : Left x l
  good : Valid x
  asc : Asc x B
  gaps : Gaps x B
  early : Early x B l
def WithRank (x : P (b+1)) (j : ℕ) : Prop :=
  ∃ m, Peak x m ∧ (slots x (m+1) (b+1)).card = j+1
def Chain (x : P (b+1)) (B l j : ℕ) : Prop := Marked x B l ∧ WithRank x j
lemma peak_exists (p : P (b+1)) : ∃ m, Peak p m := by
  obtain ⟨m,h,e⟩ := onto p (show b < b+1 by omega)
  exact ⟨m,h,by omega⟩
lemma peak_ne_end (tip : Left p l) (lt : l < b) (pk : Peak p m) : m < b := by
  have := tip.tip
  unfold Peak at pk
  by_contra h
  have eq : m = b := by omega
  subst m; omega
lemma Asc.small (a : Asc p B) (pk : Peak p m) (mb : B ≤ b) {u : ℕ}
    (mu : m < u) (ub : u < b+1) : atN p u < B := by
  by_contra! h
  have := bound p ub
  have := pk.2
  have := a m u mu ub (by omega) h
  omega
lemma slots_terminal (p : P (b+1)) {a : ℕ} (ab : a ≤ b)
    (h : ∀ r, a ≤ r → r < b → atN p b < atN p r) :
    (slots p a (b+1)).card = (slots p a b).card + 1 := by
  have cut : Cut p a (b+1) b := by
    refine ⟨ab,by omega,?_⟩
    intro u v au ub bv vn
    have : v = b := by omega
    subst v; exact h u au ub
  have eq : slots p a (b+1) = insert b (slots p a b) := by
    ext i
    rw [in_slots,Finset.mem_insert,in_slots]
    rcases lt_trichotomy i b with lt|eq|gt
    · rw [cut.before lt, or_iff_right lt.ne]
    · subst i; exact iff_of_true cut (Or.inl rfl)
    · unfold Cut
      omega
  rw [eq,Finset.card_insert_of_notMem]
  exact fun hb => (Nat.lt_irrefl _) (in_slots.mp hb).2.1
lemma Marked.toK (u : Marked p B l) (lo : l < B) (hi : B ≤ b) (r : WithRank p j) :
    K p l j := by
  obtain ⟨m,pk,size⟩ := r
  have mb := peak_ne_end u.left (by omega) pk
  have high : Above p m b l := fun v mv vb => u.early m v mv vb (by have := pk.2; omega)
  have e := slots_terminal p (show m+1 ≤ b by omega)
    (fun v mv vb => by rw [u.left.tip]; exact high v (by omega) vb)
  exact ⟨u.left,⟨m,mb,pk,high,by omega⟩,u.good⟩
lemma K.fullRank (h : K p l j) : WithRank p j := by
  obtain ⟨left,⟨m,mb,pk,high,r⟩,_⟩ := h
  refine ⟨m,pk,?_⟩
  rw [slots_terminal p (show m+1 ≤ b by omega),r]
  intro u mu ub; rw [left.tip]; exact high u (by omega) ub
lemma chain_zero (lo : l < b) : Chain p b l j ↔ K p l j := by
  refine ⟨fun h => h.1.toK lo le_rfl h.2,fun h => ⟨?_,K.fullRank h⟩⟩
  obtain ⟨left,⟨m,_,pk,high,_⟩,v⟩ := h
  have one : ∀ i, i < b+1 → b ≤ atN p i → i = m := by
    intro i ib hi
    have := bound p ib
    exact inj p ib pk.1 (by have := pk.2; omega)
  refine ⟨left,v,?_,?_,?_⟩
  · intro u w uw wb hu hw
    have := one u (by omega) hu
    have := one w wb hw
    omega
  · intro u v w z uv vw wz zn hu _ hw _
    have := one u (by omega) hu
    have := one w (by omega) hw
    omega
  · intro u v uv vb hu
    exact high v (by have := one u (by omega) hu; omega) vb
lemma Ins.maxRestrict (h : Ins i (b+1) p q) (v : Valid q) : Valid p := by
  apply h.select.mpr
  rw [Valid,SkewGluing.official] at v
  exact v.restrict fun _ _ => trivial
lemma Ins.delMarked (h : Ins i (b+1) p q) (lo : l < B) (hi : B ≤ b)
    (g : Marked q B l) : Marked p B l ∧ ∀ m, Peak p m → Cut p (m+1) (b+1) i := by
  have ib : i ≤ b := by
    have := h.ab
    by_contra! e
    have eq : i = b+1 := by omega
    have f := h.fresh
    rw [eq,g.left.tip] at f
    omega
  have before : ∀ u, u < b+1 → B ≤ atN p u → u < i := by
    intro u ub hu
    by_contra! iu
    have le := bound p ub
    have r := h.maxRight iu ub
    have f := h.fresh
    have := g.asc i (u+1) (by omega) (by omega) (by omega) (by omega)
    omega
  have asc : Asc p B := by
    intro u v uv vb hu hv
    have vi := before v vb hv
    rw [← h.maxLeft vi] at hv ⊢
    rw [← h.maxLeft (show u < i by omega)] at hu ⊢
    exact g.asc u v uv (by omega) hu hv
  refine ⟨⟨⟨?_,?_⟩,h.maxRestrict g.good,asc,?_,?_⟩,?_⟩
  · rw [← h.maxRight ib (by omega),g.left.tip]
  · intro u v uv vb ul vl
    rw [← h.maxOld (show u < b+1 by omega)] at ul ⊢
    rw [← h.maxOld (show v < b+1 by omega)] at vl ⊢
    exact g.left.ord _ _ (up_mono i uv) (up_bd i vb) ul vl
  · intro u v w z uv vw wz zb hu hv hw hz
    have e := h.maxOld (show u < b+1 by omega)
    have f := h.maxOld (show v < b+1 by omega)
    have k := h.maxOld (show w < b+1 by omega)
    have r := h.maxOld zb
    rw [← e] at hu
    rw [← f] at hv ⊢
    rw [← k] at hw
    rw [← r] at hz ⊢
    exact g.gaps _ _ _ _ (up_mono i uv) (up_mono i vw) (up_mono i wz) (up_bd i zb) hu hv hw hz
  · intro u v uv vb hu
    rw [← h.maxOld (show u < b+1 by omega)] at hu
    rw [← h.maxOld (show v < b+1 by omega)]
    exact g.early _ _ ((up_mono i).monotone uv) (up_bd i vb) hu
  · intro m pk
    have pm := pk.2
    have mi := before m pk.1 (by omega)
    refine ⟨mi,by omega,?_⟩
    intro u v mu ui iv vb
    have su := asc.small pk hi (show m < u by omega) (by omega)
    have sv := asc.small pk hi (show m < v by omega) vb
    have r := g.gaps m u i (v+1) mu ui (by omega) (by omega)
      (by rw [h.maxLeft mi]; omega) (by rw [h.maxLeft ui]; omega)
      (by rw [h.fresh]; omega) (by rw [h.maxRight iv vb]; omega)
    rwa [h.maxLeft ui,h.maxRight iv vb] at r
end LastCode
namespace LastCode
variable {b B l j i m : ℕ} {p : P (b+1)} {q : P (b+1+1)}
lemma Ins.maxDown (h : Ins i (b+1) p q) {r : ℕ} (rn : r < b+1+1) (ne : r ≠ i) :
    atN q r = atN p (down i r) := by
  have e := h.maxOld (down_bd h.ab rn ne)
  rwa [up_down ne] at e
lemma down_lt {r s : ℕ} (t : r < s) (hr : r ≠ i) (hs : s ≠ i) :
    down i r < down i s := by
  rw [← (up_mono i).lt_iff_lt,up_down hr,up_down hs]
  exact t
lemma Ins.addMarked (h : Ins i (b+1) p q) (lo : l < B) (hi : B ≤ b)
    (g : Marked p B l) (pk : Peak p m) (cut : Cut p (m+1) (b+1) i) : Marked q B l := by
  have ⟨mi,ib,sep⟩ := cut
  have ib' : i ≤ b := by omega
  have pm := pk.2
  have fresh := h.fresh
  have low : ∀ v, i < v → v < b+1+1 → atN q v < B := by
    intro v iv vb
    cases v with
    | zero => omega
    | succ v =>
      rw [h.maxRight (by omega) (by omega)]
      exact g.asc.small pk hi (by omega) (by omega)
  have near : ∀ v, v < b+1+1 → B ≤ atN q v → v ≤ i := by
    intro v vb big
    by_contra! gt
    have := low v gt vb
    omega
  have away : ∀ v, atN q v < B → v ≠ i := by
    intro v small e; subst v; omega
  refine ⟨⟨by rw [h.maxRight ib' (by omega),g.left.tip],?_⟩,
    (h.maxValid pk (Or.inr cut)).mp g.good,?_,?_,?_⟩
  · intro u v uv vb ul vl
    have nu := away u (by omega)
    have nv := away v (by omega)
    rw [h.maxDown (by omega) nu] at ul ⊢
    rw [h.maxDown (by omega) nv] at vl ⊢
    exact g.left.ord _ _ (down_lt uv nu nv) (down_bd ib' vb nv) ul vl
  · intro u v uv vb hu hv
    have vi := near v vb hv
    rw [h.maxLeft (show u < i by omega)] at hu ⊢
    rcases vi.eq_or_lt with e|lt
    · subst v
      rw [fresh]
      exact bound p (by omega)
    · rw [h.maxLeft lt] at hv ⊢
      exact g.asc u v uv (by omega) hu hv
  · intro u v w z uv vw wz zb hu hv hw hz
    have wi := near w (by omega) hw
    have nz := away z hz
    rw [h.maxLeft (show v < i by omega)] at hv ⊢
    rw [h.maxLeft (show u < i by omega)] at hu
    rw [h.maxDown zb nz] at hz ⊢
    have zb' := down_bd h.ab zb nz
    rcases wi.eq_or_lt with e|lt
    · subst w
      have iz : i ≤ down i z := by unfold down; split <;> omega
      rcases lt_or_ge v m with vm|vm
      · exact g.gaps u v m _ uv vm (by omega) zb' hu hv (by omega) hz
      · have mv : m < v := by
          by_contra! e
          have eq : v = m := by omega
          subst v; omega
        exact sep _ _ mv vw iz zb'
    · rw [h.maxLeft lt] at hw
      have wz' : w < down i z := by unfold down; split <;> omega
      exact g.gaps u v w _ uv vw wz' zb' hu hv hw hz
  · intro u v uv vb hu
    have ui := near u (by omega) hu
    rcases lt_trichotomy v i with vi|vi|vi
    · rw [h.maxLeft vi]
      rw [h.maxLeft (show u < i by omega)] at hu
      exact g.early u v uv (by omega) hu
    · subst v; omega
    · cases v with
      | zero => omega
      | succ v =>
        rw [h.maxRight (by omega) (by omega)]
        exact g.early m v (by omega) (by omega) (by omega)
def Ready (p : P (b+1)) (B l j : ℕ) :=
  Marked p B l ∧ ∃ m, Peak p m ∧ j+1 ≤ (slots p (m+1) (b+1)).card
def AddLast (p : P (b+1)) (q : P (b+1+1)) (j : ℕ) :=
  ∃ m i, Peak p m ∧ Cut p (m+1) (b+1) i ∧ Ins i (b+1) p q ∧
    (slots p i (b+1)).card = j+1
lemma AddLast.peak (h : Ins i (b+1) p q) : Peak q i :=
  ⟨Nat.lt_succ_of_le h.ab,by rw [h.fresh]⟩
lemma AddLast.old_unique {p' : P (b+1)} (h : AddLast p q j) (g : AddLast p' q j) : p = p' := by
  obtain ⟨_,i,_,_,a,_⟩ := h
  obtain ⟨_,k,_,_,c,_⟩ := g
  have ik := peak_unique (AddLast.peak a) (AddLast.peak c)
  subst k
  exact a.uniqueOld c
lemma AddLast.new_unique {q' : P (b+1+1)} (h : AddLast p q j) (g : AddLast p q' j) : q = q' := by
  obtain ⟨m,i,t,u,a,e⟩ := h
  obtain ⟨m',k,t',v,c,f⟩ := g
  have := peak_unique t t'
  subst m'
  have ik := Stop.unique (Or.inr u) (Or.inr v) (e.trans f.symm)
  subst k
  exact a.unique c
lemma ready_add (lo : l < B) (hi : B ≤ b) (h : Ready p B l j) :
    ∃ q, Chain q B l j ∧ AddLast p q j := by
  obtain ⟨g,m,pk,hr⟩ := h
  obtain ⟨i,⟨cut,sz⟩,_⟩ := rankedCut p _ _ (j+1) hr
  have c : Cut p (m+1) (b+1) i := by
    rcases cut with eq|c
    · have e : slots p i (b+1) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro t ht
        obtain ⟨_,_,_⟩ := in_slots.mp ht
        omega
      simp [e] at sz
    exact c
  obtain ⟨q,a⟩ := makeIns c.2.1.le le_rfl p
  exact ⟨q,⟨a.addMarked lo hi g pk c,i,AddLast.peak a,a.maxSize.trans sz⟩,m,i,pk,c,a,sz⟩
lemma chain_del (lo : l < B) (hi : B ≤ b) (h : Chain q B l j) :
    ∃ p, Ready p B l j ∧ AddLast p q j := by
  obtain ⟨g,i,pk,sz⟩ := h
  obtain ⟨p,a⟩ := removeIns (Nat.le_of_lt_succ pk.1) le_rfl (Nat.succ.inj pk.2)
  obtain ⟨mp,c⟩ := a.delMarked lo hi g
  obtain ⟨m,t⟩ := peak_exists p
  have eq := a.maxSize.symm.trans sz
  have sub := (show Stop p (m+1) (b+1) i from Or.inr (c m t)).sub
  exact ⟨p,⟨mp,m,t,eq ▸ Finset.card_le_card sub⟩,m,i,t,c m t,a,eq⟩
theorem cardRel {α β : Type} (R : α → β → Prop)
    (f : ∀ a, ∃ b, R a b) (g : ∀ b, ∃ a, R a b)
    (left : ∀ a a' b, R a b → R a' b → a = a')
    (right : ∀ a b b', R a b → R a b' → b = b') :
    Nat.card α = Nat.card β := by
  refine Nat.card_congr (Equiv.ofBijective (fun a => (f a).choose) ⟨?_,?_⟩)
  · intro a a' e
    change (f a).choose = (f a').choose at e
    exact left _ _ _ (e ▸ (f a).choose_spec) (f a').choose_spec
  · intro b
    obtain ⟨a,h⟩ := g b
    exact ⟨a,right _ _ _ (f a).choose_spec h⟩
theorem step_card (lo : l < B) (hi : B ≤ b) (j : ℕ) :
    Nat.card {p : P (b+1) // Ready p B l j} =
    Nat.card {q : P (b+1+1) // Chain q B l j} := by
  apply cardRel (fun p q => AddLast p.val q.val j)
  · intro p
    obtain ⟨q,h,a⟩ := ready_add lo hi p.property
    exact ⟨⟨q,h⟩,a⟩
  · intro q
    obtain ⟨p,h,a⟩ := chain_del lo hi q.property
    exact ⟨⟨p,h⟩,a⟩
  · exact fun _ _ _ h g => Subtype.ext (AddLast.old_unique h g)
  · exact fun _ _ _ h g => Subtype.ext (AddLast.new_unique h g)
end LastCode
noncomputable section
namespace LastCode
variable {B b l k j c : ℕ} {p : P (b+1)}
lemma ready_rank (g : Marked p B l) (pk : Peak p j) (s : ℕ) :
    Ready p B l s ↔ s+1 ≤ (slots p (j+1) (b+1)).card := by
  refine ⟨?_,fun e => ⟨g,j,pk,e⟩⟩
  rintro ⟨_,m,t,h⟩
  rwa [peak_unique t pk] at h
lemma ready_exact (j : ℕ) :
    (Ready p B l j ∧ WithRank p j) ↔ Chain p B l j := by
  refine ⟨fun h => ⟨h.1.1,h.2⟩,?_⟩
  rintro ⟨g,r⟩
  obtain ⟨m,t,e⟩ := r
  exact ⟨⟨g,m,t,e.ge⟩,m,t,e⟩
lemma ready_rest (j : ℕ) :
    (Ready p B l j ∧ ¬ WithRank p j) ↔ Ready p B l (j+1) := by
  constructor
  · rintro ⟨⟨g,m,t,e⟩,ne⟩
    have z : (slots p (m+1) (b+1)).card ≠ j+1 := fun u => ne ⟨m,t,u⟩
    exact ⟨g,m,t,by omega⟩
  · rintro ⟨g,m,t,e⟩
    refine ⟨⟨g,m,t,by omega⟩,?_⟩
    rintro ⟨r,tr,u⟩
    rw [peak_unique tr t] at u
    omega
def tails (B l c j : ℕ) := Nat.card {p : P (B+c+1) // Chain p B l j}
theorem tail_step (lo : l < B) (c j : ℕ) :
    tails B l (c+1) j = tails B l c j + tails B l (c+1) (j+1) := by
  unfold tails
  rw [← Nat.add_assoc B c 1,← step_card lo (Nat.le_add_right B c),
      ← step_card lo (Nat.le_add_right B c) (j+1), count_cases _ (fun p => WithRank p j)]
  congr 1
  · exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ => ready_exact j))
  · exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ => ready_rest j))
lemma tail_none (h : b < j) : Nat.card {p : P (b+1) // Chain p B l j} = 0 := by
  have : IsEmpty {p : P (b+1) // Chain p B l j} := by
    constructor
    rintro ⟨p,_,m,_,eq⟩
    have := slot_bound (m:=m) p
    omega
  exact Nat.card_of_isEmpty
def mult (c t : ℕ) : ℕ :=
  if c = 0 then (if t = 0 then 1 else 0) else (t+(c-1)).choose (c-1)
lemma mult_pascal (c t : ℕ) : mult (c+1) (t+1) = mult c (t+1) + mult (c+1) t := by
  cases c with
  | zero => simp [mult]
  | succ c =>
    simp only [mult,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    rw [show t+1+(c+1) = (t+(c+1))+1 by omega,Nat.choose_succ_succ]
    rw [show t+1+c = t+(c+1) by omega]
def expand (l k c j : ℕ) :=
  ∑ t ∈ Finset.range (k+1), mult c t * kCount (l+1+k) l (j+t)
theorem expand_step (l k c j : ℕ) :
    expand l k (c+1) j = expand l k c j + expand l k (c+1) (j+1) := by
  unfold expand
  rw [Finset.sum_range_succ',Finset.sum_range_succ' (fun t => mult c t * kCount (l+1+k) l (j+t)),
    Finset.sum_range_succ (fun t => mult (c+1) t * kCount (l+1+k) l (j+1+t))]
  have z : mult (c+1) 0 = mult c 0 := by cases c <;> simp [mult]
  rw [k_out (show k < j+1+k by omega),mul_zero,add_zero,add_zero,z,add_right_comm _ _ (∑ t ∈ Finset.range k, _),
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mult_pascal,add_mul,show j+1+t = j+(t+1) by omega]
lemma expand_zero (h : k < j) : expand l k c j = 0 := by
  apply Finset.sum_eq_zero
  intro t _
  rw [k_out (show k < j+t by omega),mul_zero]
theorem tail_formula (l k c j : ℕ) : tails (l+1+k) l c j = expand l k c j := by
  induction c generalizing j with
  | zero =>
    unfold tails
    have a : Nat.card {p : P (l+1+k+0+1) // Chain p (l+1+k) l j} = kCount (l+1+k) l j :=
      Nat.card_congr (Equiv.subtypeEquivRight (fun _ => chain_zero (by omega)))
    rw [a]
    simp [expand,mult]
  | succ c ih =>
    suffices aux : ∀ n r : ℕ, l+1+k+(c+1) < r+n →
        tails (l+1+k) l (c+1) r = expand l k (c+1) r from
      aux (l+1+k+c+2) j (by omega)
    intro n
    induction n with
    | zero =>
      intro r h
      exact (tail_none (by omega)).trans (expand_zero (by omega)).symm
    | succ n rec =>
      intro r h
      rw [tail_step (show l < l+1+k by omega),expand_step,ih,rec (r+1) (by omega)]
end LastCode
end
namespace LastCode
variable {d s : ℕ} {x x' : P (d+1)}
def SortedEnd (x : P (d+1)) (s : ℕ) :=
  ∀ i k, s ≤ i → i < k → k ≤ d → atN x i < atN x k
structure Layout (x : P (d+1)) (s : ℕ) : Prop where
  hit : ∃ i, i < s ∧ atN x i = 0
  inc : SortedEnd x s
lemma Layout.pos (h : Layout x s) {u : ℕ} (su : s ≤ u) (ud : u ≤ d) : 0 < atN x u := by
  obtain ⟨i,is',z⟩ := h.hit
  by_contra! w
  have := inj x (show u < d+1 by omega) (show i < d+1 by omega) (by omega)
  omega
theorem finishPrefix (f : ℕ → ℕ) (sd : s ≤ d)
    (bd : ∀ i, i < s → f i ≤ d)
    (injf : ∀ i j, i < s → j < s → f i = f j → i = j) :
    ∃ x : P (d+1), SortedEnd x s ∧ ∀ i, i < s → atN x i = f i := by
  let U := (Finset.range s).image f
  let V := Finset.range (d+1) \ U
  have sub : U ⊆ Finset.range (d+1) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (bd j (Finset.mem_range.mp hj)))
  have cu : U.card = s := by
    refine (Finset.card_image_iff.mpr ?_).trans (Finset.card_range _)
    exact fun i hi j hj e => injf _ _ (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) e
  have cv : V.card = d+1-s := by
    unfold V
    rw [Finset.card_sdiff_of_subset sub,Finset.card_range,cu]
  let e := V.orderEmbOfFin cv
  let g := fun i : ℕ => if h : s ≤ i ∧ i ≤ d then e ⟨i-s,by omega⟩ else f i
  have back : ∀ i, s ≤ i → i ≤ d → g i ∈ V := by
    intro i si ib
    unfold g; rw [dif_pos ⟨si,ib⟩]; exact V.orderEmbOfFin_mem cv _
  have ord : ∀ i j, s ≤ i → i < j → j ≤ d → g i < g j := by
    intro i j si ij jd
    unfold g
    rw [dif_pos (show s ≤ i ∧ i ≤ d by omega),dif_pos (show s ≤ j ∧ j ≤ d by omega)]
    apply e.strictMono
    simp only [Fin.lt_def]; omega
  have front : ∀ i, i < s → g i = f i := fun i hi => dif_neg (by omega)
  have hb : ∀ i, i < d+1 → g i < d+1 := by
    intro i hi
    rcases lt_or_ge i s with h|h
    · rw [front i h]; exact Nat.lt_succ_of_le (bd _ h)
    exact Finset.mem_range.mp (Finset.mem_sdiff.mp (back i h (by omega))).1
  have neq : ∀ i j, i < j → j < d+1 → g i ≠ g j := by
    intro i j ij jb eq
    by_cases si : s ≤ i
    · exact (ord i j si ij (by omega)).ne eq
    rw [front i (by omega)] at eq
    by_cases sj : s ≤ j
    · exact (Finset.mem_sdiff.mp (back j sj (by omega))).2
        (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),eq⟩)
    rw [front j (by omega)] at eq
    exact ij.ne (injf i j (by omega) (by omega) eq)
  obtain ⟨y,hy⟩ := realize g hb (by
    intro i j hi hj eq
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (neq i j h hj eq)
    · exact h
    · exact False.elim (neq j i h hi eq.symm))
  refine ⟨y,?_,fun i hi => (hy i (by omega)).trans (front i hi)⟩
  intro i j si ij jd
  rw [hy i (by omega),hy j (by omega)]
  exact ord _ _ si ij jd
theorem prefix_unique (a : SortedEnd x s) (b : SortedEnd x' s)
    (e : ∀ i, i < s → atN x i = atN x' i) : x = x' := by
  apply extP
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro ib
    by_cases is' : i < s
    · exact e i is'
    obtain ⟨j,jb,eq⟩ := onto x' (bound x ib)
    obtain ⟨k,kb,f⟩ := onto x (bound x' ib)
    have ji : ¬j < i := fun lt => lt.ne (inj x jb ib ((ih j lt jb).trans eq))
    have ki : ¬k < i := fun lt => lt.ne (inj x' kb ib ((ih k lt kb).symm.trans f))
    by_cases ij : i = j
    · subst j; exact eq.symm
    by_cases ik : i = k
    · subst k; exact f
    have := a i k (by omega) (by omega) (by omega)
    have := b i j (by omega) (by omega) (by omega)
    omega
end LastCode
namespace LastCode
variable {b d t B s : ℕ} {z : P (b+1)} {x : P (d+1)} {y : P (t+1)}
structure Sizes (b d t B s : ℕ) : Prop where
  split : b = s+1+t
  size : b = B+1+d
  sd : s ≤ d
structure Raw (z : P (b+1)) (B s : ℕ) : Prop where
  front : ∀ i, i < s → B+1 ≤ atN z i
  hit : ∃ i, i < s ∧ atN z i = B+1
  zero : atN z s = 0
def liftTail (x : P (d+1)) (B s v : ℕ) :=
  if v < B then v+1 else B+1+atN x (s+(v-B))
structure Weave (z : P (b+1)) (x : P (d+1)) (y : P (t+1)) (B s : ℕ) : Prop where
  sz : Sizes b d t B s
  lay : Layout x s
  first : ∀ i, i < s → atN z i = B+1+atN x i
  zero : atN z s = 0
  last : ∀ r, r ≤ t → atN z (s+1+r) = liftTail x B s (atN y r)
lemma Sizes.bt (sz : Sizes b d t B s) : B ≤ t := by
  obtain ⟨_,_,_⟩ := sz
  omega
lemma Sizes.index (sz : Sizes b d t B s) {v : ℕ} (bv : B ≤ v) (vt : v ≤ t) :
    s+(v-B) ≤ d := by obtain ⟨_,_,_⟩ := sz; omega
lemma Sizes.high (sz : Sizes b d t B s) (lay : Layout x s) {v : ℕ}
    (bv : B ≤ v) (vt : v ≤ t) : B+1 < liftTail x B s v := by
  have := lay.pos (Nat.le_add_right s _) (sz.index bv vt)
  rw [liftTail,if_neg (not_lt.mpr bv)]; omega
lemma Sizes.mon (sz : Sizes b d t B s) (lay : Layout x s) {u v : ℕ}
    (uv : u < v) (vt : v ≤ t) : liftTail x B s u < liftTail x B s v := by
  by_cases bv : v < B
  · simp only [liftTail,if_pos bv,if_pos (show u < B by omega)]; omega
  by_cases bu : u < B
  · have := sz.high lay (not_lt.mp bv) vt
    have e : liftTail x B s u = u+1 := if_pos bu
    rw [e]; omega
  have := lay.inc (s+(u-B)) (s+(v-B)) (by omega) (by omega) (sz.index (not_lt.mp bv) vt)
  simp only [liftTail,if_neg bu,if_neg bv]
  omega
lemma Sizes.inj (sz : Sizes b d t B s) (lay : Layout x s) {u v : ℕ}
    (ut : u ≤ t) (vt : v ≤ t) (e : liftTail x B s u = liftTail x B s v) : u = v := by
  rcases lt_trichotomy u v with lt|lt|lt
  · exact False.elim ((sz.mon lay lt vt).ne e)
  · exact lt
  · exact False.elim ((sz.mon lay lt ut).ne e.symm)
lemma Weave.raw (w : Weave z x y B s) : Raw z B s := by
  obtain ⟨i,h,e⟩ := w.lay.hit
  exact ⟨fun j hj => by rw [w.first j hj]; omega,
    ⟨i,h,by rw [w.first i h,e,add_zero]⟩,w.zero⟩
lemma Weave.unique (w : Weave z x y B s) {z' : P (b+1)} (w' : Weave z' x y B s) :
    z = z' := by
  have := w.sz.split
  apply extP
  intro i ib
  rcases lt_trichotomy i s with h|h|h
  · rw [w.first i h,w'.first i h]
  · subst i; rw [w.zero,w'.zero]
  · obtain ⟨r,rt,eq⟩ : ∃ r, r ≤ t ∧ i = s+1+r := ⟨i-(s+1),by omega,by omega⟩
    subst i
    rw [w.last r rt,w'.last r rt]
lemma Weave.factors (w : Weave z x y B s) {x' : P (d+1)} {y' : P (t+1)}
    (w' : Weave z x' y' B s) : x = x' ∧ y = y' := by
  have eq : x = x' := by
    apply prefix_unique w.lay.inc w'.lay.inc
    intro i hi
    exact Nat.add_left_cancel ((w.first i hi).symm.trans (w'.first i hi))
  subst x'
  refine ⟨rfl,extP ?_⟩
  intro i hi
  exact w.sz.inj w.lay (Nat.le_of_lt_succ (bound y hi)) (Nat.le_of_lt_succ (bound y' hi))
    ((w.last i (by omega)).symm.trans (w'.last i (by omega)))
theorem weave_make (sz : Sizes b d t B s) (lay : Layout x s) (y : P (t+1)) :
    ∃ z : P (b+1), Weave z x y B s := by
  have split := sz.split
  have size := sz.size
  have sd := sz.sd
  let g := fun i => if i < s then B+1+atN x i else if i = s then 0
    else liftTail x B s (atN y (i-(s+1)))
  have front : ∀ i, i < s → g i = B+1+atN x i := fun i h => if_pos h
  have mid : g s = 0 := by simp [g]
  have back : ∀ i, s < i → g i = liftTail x B s (atN y (i-(s+1))) := by
    intro i hi
    simp only [g,if_neg (show ¬i < s by omega),if_neg hi.ne']
  have bd : ∀ i, i < b+1 → g i < b+1 := by
    intro i ib
    rcases lt_trichotomy i s with h|h|h
    · rw [front i h]; have := bound x (show i < d+1 by omega); omega
    · subst i; rw [mid]; omega
    · rw [back i h,liftTail]
      have := bound y (show i-(s+1) < t+1 by omega)
      split
      · omega
      · rename_i hi
        have e := sz.index (not_lt.mp hi) (by omega)
        have := bound x (Nat.lt_succ_of_le e)
        omega
  have sep : ∀ i j, i < j → j < b+1 → g i ≠ g j := by
    intro i j ij jb eq
    rcases lt_trichotomy j s with h|h|h
    · rw [front j h,front i (by omega)] at eq
      exact ij.ne (inj x (by omega) (by omega) (by omega))
    · subst j; rw [mid,front i ij] at eq; omega
    · rw [back j h] at eq
      have v := bound y (show j-(s+1) < t+1 by omega)
      rcases lt_trichotomy i s with r|r|r
      · rw [front i r,liftTail] at eq
        split at eq
        · omega
        · rename_i ge
          have e := sz.index (not_lt.mp ge) (by omega)
          have u := inj x (show i < d+1 by omega) (Nat.lt_succ_of_le e) (Nat.add_left_cancel eq)
          omega
      · subst i; rw [mid,liftTail] at eq; split at eq <;> omega
      · rw [back i r] at eq
        have u := bound y (show i-(s+1) < t+1 by omega)
        have e := sz.inj lay (Nat.le_of_lt_succ u) (Nat.le_of_lt_succ v) eq
        have := inj y (by omega) (by omega) e
        omega
  obtain ⟨z,hz⟩ := realize g bd (by
    intro i j u v e
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (sep i j h v e)
    · exact h
    · exact False.elim (sep j i h u e.symm))
  refine ⟨z,sz,lay,fun i hi => (hz i (by omega)).trans (front i hi),
    (hz s (by omega)).trans mid,?_⟩
  intro r rt
  rw [hz _ (by omega),back _ (by omega),Nat.add_sub_cancel_left]
theorem weave_read (sz : Sizes b d t B s) (r : Raw z B s) :
    ∃ (x : P (d+1)) (y : P (t+1)), Weave z x y B s := by
  have split := sz.split
  have size := sz.size
  obtain ⟨x,inc,e⟩ := finishPrefix (fun i => atN z i - (B+1)) sz.sd
    (fun i hi => by have := bound z (show i < b+1 by omega); omega) (by
      intro i j u v eq
      have := r.front i u
      have := r.front j v
      exact inj z (by omega) (by omega) (by omega))
  have pre : ∀ i, i < s → atN z i = B+1+atN x i := by
    intro i hi; rw [e i hi]; have := r.front i hi; omega
  obtain ⟨h,hs,hit⟩ := r.hit
  have lay : Layout x s := ⟨⟨h,hs,by have := pre h hs; omega⟩,inc⟩
  have one : ∀ i, ∃ v, i ≤ t → v ≤ t ∧ atN z (s+1+i) = liftTail x B s v := by
    intro i
    by_cases it : i ≤ t
    · have ib : s+1+i < b+1 := by omega
      have val := bound z ib
      have ne := inj z ib (show s < b+1 by omega)
      have zero := r.zero
      by_cases sm : atN z (s+1+i) ≤ B
      · refine ⟨atN z (s+1+i)-1,fun _ => ⟨by have := sz.bt; omega,?_⟩⟩
        rw [liftTail,if_pos (by omega)]; omega
      obtain ⟨k,kd,eq⟩ := onto x (show atN z (s+1+i)-(B+1) < d+1 by omega)
      have sk : s ≤ k := by
        by_contra! u
        have a := pre k u
        have := inj z ib (show k < b+1 by omega) (by omega)
        omega
      refine ⟨B+(k-s),fun _ => ⟨by omega,?_⟩⟩
      rw [liftTail,if_neg (by omega),show s+(B+(k-s)-B) = k by omega]; omega
    · exact ⟨0,fun hi => False.elim (it hi)⟩
  choose f hf using one
  obtain ⟨y,hy⟩ := realize (n:=t+1) f (fun i it => Nat.lt_succ_of_le (hf i (by omega)).1)
    (by
      intro i j u v eq
      have a := (hf i (by omega)).2
      have c := (hf j (by omega)).2
      rw [eq] at a
      exact Nat.add_left_cancel (inj z (by omega) (by omega) (a.trans c.symm)))
  refine ⟨x,y,sz,lay,pre,r.zero,?_⟩
  intro i hi
  rw [hy i (by omega)]
  exact (hf i hi).2
end LastCode
namespace LastCode
open SkewGluing
variable {b d t B s l : ℕ} {z : P (b+1)} {x : P (d+1)} {y : P (t+1)}
lemma Weave.rel (w : Weave z x y B s) {i j : ℕ} (it : i ≤ t) (jt : j ≤ t) :
    atN z (s+1+i) < atN z (s+1+j) ↔ atN y i < atN y j := by
  rw [w.last i it,w.last j jt]
  have u := Nat.le_of_lt_succ (bound y (Nat.lt_succ_of_le it))
  have v := Nat.le_of_lt_succ (bound y (Nat.lt_succ_of_le jt))
  refine ⟨fun lt => ?_, fun a => w.sz.mon w.lay a v⟩
  rcases lt_trichotomy (atN y i) (atN y j) with h|h|h
  · exact h
  · rw [h] at lt; exact False.elim (lt_irrefl _ lt)
  · exact False.elim (lt_asymm lt (w.sz.mon w.lay h u))
lemma Weave.mark (w : Weave z x y B s) {i : ℕ} (it : i ≤ t) :
    B+1 < atN z (s+1+i) ↔ B ≤ atN y i := by
  rw [w.last i it]
  by_cases h : B ≤ atN y i
  · exact iff_of_true (w.sz.high w.lay h (Nat.le_of_lt_succ (bound y (by omega)))) h
  rw [liftTail,if_pos (by omega)]
  omega
lemma Weave.small (w : Weave z x y B s) (lo : l < B) {i : ℕ} (it : i ≤ t) :
    atN z (s+1+i) ≤ l+1 ↔ atN y i ≤ l := by
  by_cases h : B ≤ atN y i
  · have := (w.mark it).mpr h; omega
  rw [w.last i it,liftTail,if_pos (by omega)]
  omega
lemma Weave.tip (w : Weave z x y B s) (lo : l < B) : atN z b = l+1 ↔ atN y t = l := by
  rw [congrArg (atN z) w.sz.split]
  by_cases h : B ≤ atN y t
  · have := (w.mark (le_refl t)).mpr h; omega
  rw [w.last t le_rfl,liftTail,if_pos (by omega)]
  omega
lemma Weave.left (w : Weave z x y B s) (lo : l < B) :
    Left z (l+1) ↔ Left y l := by
  have split := w.sz.split
  constructor
  · rintro ⟨tip,ord⟩
    refine ⟨(w.tip lo).mp tip,?_⟩
    intro i j ij jt il jl
    apply (w.rel (by omega) (by omega)).mp
    exact ord _ _ (by omega) (by omega) ((w.small lo (by omega)).mpr il)
      ((w.small lo (by omega)).mpr jl)
  · rintro ⟨tip,ord⟩
    refine ⟨(w.tip lo).mpr tip,?_⟩
    intro i j ij jb il jl
    have si : s ≤ i := by
      by_contra! h
      have := w.raw.front i h
      omega
    rcases si.eq_or_lt with eq|lt
    · subst i
      rw [w.zero]
      have e := inj z (show j < b+1 by omega) (show s < b+1 by omega)
      have := w.zero; omega
    obtain ⟨u,ut,rfl⟩ : ∃ u, u < t ∧ i = s+1+u := ⟨i-(s+1),by omega,by omega⟩
    obtain ⟨v,vt,rfl⟩ : ∃ v, v < t ∧ j = s+1+v := ⟨j-(s+1),by omega,by omega⟩
    exact (w.rel ut.le vt.le).mpr (ord u v (by omega) vt
      ((w.small lo ut.le).mp il) ((w.small lo vt.le).mp jl))
lemma Weave.tail_tests (w : Weave z x y B s) (S : Fin (b+1)) (hs : S.val = s) :
    (Clean (values z) (Tail S) ↔ Valid y) ∧
    (Rising (values z) (Tail S) (B+1) ↔ Asc y B) ∧
    (Separated (values z) (Tail S) (B+1) ↔ Gaps y B) := by
  have split := w.sz.split
  let f : Fin (t+1) → Fin (b+1) := fun i => ⟨s+1+i.val,by omega⟩
  have mono : StrictMono f := by
    intro i j h
    simp only [f,Fin.lt_def]; omega
  have mem : ∀ i, Tail S i ↔ ∃ j, f j = i := by
    intro i
    unfold Tail
    constructor
    · intro si
      exact ⟨⟨i.val-(s+1),by omega⟩,Fin.ext (show s+1+(i.val-(s+1)) = i.val by omega)⟩
    · rintro ⟨j,rfl⟩; simp only [f,Fin.lt_def]; omega
  have rel : ∀ i j, values z (f i) < values z (f j) ↔ atN y i.val < atN y j.val := by
    intro i j
    unfold values
    rw [← readFin z,← readFin z]
    exact w.rel (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
  have mark : ∀ i, B+1 < values z (f i) ↔ B ≤ atN y i.val := by
    intro i
    unfold values
    rw [← readFin z]; exact w.mark (Nat.le_of_lt_succ i.isLt)
  have low : ∀ i, values z (f i) ≤ B+1 ↔ atN y i.val < B := by
    intro i; rw [← not_lt,mark,not_le]
  have sel : Selection z (Tail S) y (OrderEmbedding.ofStrictMono f mono) := by
    refine ⟨mem,fun i j => ?_⟩
    have := rel i j
    rw [readFin,readFin] at this
    exact this.symm
  refine ⟨sel.clean.symm,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro a i j ij jt hi hj
    let u : Fin (t+1) := ⟨i,by omega⟩
    let v : Fin (t+1) := ⟨j,jt⟩
    exact (rel u v).mp (a _ _ ((mem _).mpr ⟨u,rfl⟩) ((mem _).mpr ⟨v,rfl⟩)
      (mono (show u < v from ij)) ((mark u).mpr hi) ((mark v).mpr hj))
  · intro a i j ti tj ij hi hj
    obtain ⟨u,rfl⟩ := (mem i).mp ti
    obtain ⟨v,rfl⟩ := (mem j).mp tj
    exact (rel u v).mpr (a _ _ (mono.lt_iff_lt.mp ij) v.isLt
      ((mark u).mp hi) ((mark v).mp hj))
  · intro a i j k r ij jk kr rt hi hj hk hr
    let I : Fin (t+1) := ⟨i,by omega⟩
    let J : Fin (t+1) := ⟨j,by omega⟩
    let K : Fin (t+1) := ⟨k,by omega⟩
    let R : Fin (t+1) := ⟨r,rt⟩
    exact (rel R J).mp (a _ _ _ _ ((mem _).mpr ⟨I,rfl⟩) ((mem _).mpr ⟨J,rfl⟩)
      ((mem _).mpr ⟨K,rfl⟩) ((mem _).mpr ⟨R,rfl⟩) (mono (show I < J from ij))
      (mono (show J < K from jk)) (mono (show K < R from kr))
      ((mark I).mpr hi) ((low J).mpr hj) ((mark K).mpr hk) ((low R).mpr hr))
  · intro a i j k r ti tj tk tr ij jk kr hi hj hk hr
    obtain ⟨I,rfl⟩ := (mem i).mp ti
    obtain ⟨J,rfl⟩ := (mem j).mp tj
    obtain ⟨K,rfl⟩ := (mem k).mp tk
    obtain ⟨R,rfl⟩ := (mem r).mp tr
    exact (rel R J).mpr (a _ _ _ _ (mono.lt_iff_lt.mp ij) (mono.lt_iff_lt.mp jk)
      (mono.lt_iff_lt.mp kr) R.isLt ((mark I).mp hi) ((low J).mp hj)
      ((mark K).mp hk) ((low R).mp hr))
end LastCode
namespace LastCode
open SkewGluing
variable {b d t B s l : ℕ} {z : P (b+1)} {x : P (d+1)} {y : P (t+1)}
lemma Weave.core (w : Weave z x y B s) {H S : Fin (b+1)}
    (anchor : values z H = B+1) (sp : S.val = s)
    (rise : Rising (values z) (Tail S) (B+1)) :
    Clean (values z) (Core (values z) H S) ↔ Valid x := by
  have size := w.sz.size
  have sd := w.sz.sd
  let f : Fin (d+1) → Fin (b+1) := fun i => z.symm ⟨B+1+(x i).val,by omega⟩
  have val : ∀ i, values z (f i) = B+1+(x i).val := by
    intro i; simp [f,values]
  have fi : ∀ i : Fin (d+1), i.val < s → (f i).val = i.val := by
    intro i h
    have eq := val i
    unfold values at eq
    rw [← readFin z,← readFin x] at eq
    exact inj z (f i).isLt (by omega) (eq.trans (w.first i h).symm)
  have big : ∀ i : Fin (d+1), s ≤ i.val → B+1 < values z (f i) := by
    intro i h
    rw [val,← readFin x]
    have := w.lay.pos h (Nat.le_of_lt_succ i.isLt)
    omega
  have past : ∀ i : Fin (d+1), s ≤ i.val → Tail S (f i) := by
    intro i si
    have eq := val i
    unfold values at eq
    rw [← readFin z,← readFin x] at eq
    unfold Tail
    rcases lt_trichotomy (f i).val s with a|a|a
    · rw [w.first _ a] at eq
      have := inj x (show (f i).val < d+1 by omega) i.isLt (Nat.add_left_cancel eq)
      omega
    · rw [a,w.zero] at eq; omega
    · omega
  have mono : StrictMono f := by
    intro i j ij
    by_cases si : i.val < s
    · have := fi i si
      by_cases sj : j.val < s
      · have := fi j sj; omega
      · have := past j (not_lt.mp sj)
        unfold Tail at this; omega
    · have a := not_lt.mp si
      have c : s ≤ j.val := by omega
      have rel := w.lay.inc _ _ a ij (Nat.le_of_lt_succ j.isLt)
      rw [readFin,readFin] at rel
      rcases lt_trichotomy (f i) (f j) with lt|eq|gt
      · exact lt
      · have u := val i; rw [eq,val] at u; omega
      · have u := rise _ _ (past j c) (past i a) gt (big j c) (big i a)
        rw [val,val] at u; omega
  have sel : Selection z (Core (values z) H S) x (OrderEmbedding.ofStrictMono f mono) := by
    constructor
    · intro i
      change Core (values z) H S i ↔ ∃ j, f j = i
      constructor
      · intro a
        have ge : B+1 ≤ (z i).val := by
          rcases a with pre|hi
          · rw [← readFin]; exact w.raw.front _ (by omega)
          · rw [anchor] at hi; exact hi.le
        let r : Fin (d+1) := ⟨(z i).val-(B+1),by omega⟩
        refine ⟨x.symm r,z.injective (Fin.ext ?_)⟩
        change values z (f (x.symm r)) = (z i).val
        rw [val,Equiv.apply_symm_apply]
        exact Nat.add_sub_of_le ge
      · rintro ⟨j,rfl⟩
        rcases lt_or_ge j.val s with a|a
        · exact Or.inl (by have := fi j a; omega)
        · exact Or.inr (anchor.symm ▸ big j a)
    · intro i j
      change (x i).val < (x j).val ↔ values z (f i) < values z (f j)
      rw [val,val]; omega
  exact sel.clean.symm
theorem Weave.valid (w : Weave z x y B s) (lo : l < B) (left : Left z (l+1)) :
    Valid z ↔ Valid x ∧ Asc y B ∧ Gaps y B ∧ Valid y := by
  obtain ⟨a,as',hit⟩ := w.raw.hit
  have split := w.sz.split
  let H : Fin (b+1) := ⟨a,by omega⟩
  let S : Fin (b+1) := ⟨s,by omega⟩
  let Z : Fin (b+1) := Fin.last b
  have anchor : values z H = B+1 := (readFin z H).symm.trans hit
  have zero : values z S = 0 := (readFin z S).symm.trans w.zero
  have tip : values z Z = l+1 := (readFin z Z).symm.trans left.tip
  have first : ∀ i, i < S → values z Z < values z i := by
    intro i h
    have u := w.raw.front i.val h
    rw [readFin] at u
    rw [tip]; unfold values; omega
  have frame : Frame (values z) H S Z := by
    refine ⟨fun _ _ e => z.injective (Fin.ext e),fun i => Fin.le_last i,as',
      show s < b by omega,by rw [zero,tip]; omega,by rw [tip,anchor]; omega,?_,?_⟩
    · intro i h gt
      have is' := h.lt_or_eq
      rcases is' with u|rfl
      · rw [anchor]; exact (w.raw.front i.val u).trans_eq (readFin z i)
      · omega
    · intro i j ij il jl
      rw [tip] at il jl
      unfold values at *
      rw [← readFin z i,← readFin z j] at *
      rcases (Fin.le_last j).lt_or_eq with jb|jb
      · exact left.ord i.val j.val ij jb il jl
      · have eq : j.val = b := congrArg Fin.val jb
        have ne := left.ne (i:=i.val) (by omega)
        rw [eq,left.tip]; omega
  obtain ⟨tail,rise,sep⟩ := w.tail_tests S rfl
  rw [Valid,official,firstLow frame first,anchor]
  constructor
  · rintro ⟨co,inc,gap,thin⟩
    exact ⟨(w.core anchor rfl inc).mp co,rise.mp inc,sep.mp gap,
      tail.mp ((collapse inc gap).mpr thin)⟩
  · rintro ⟨u,inc,gap,v⟩
    have a' := rise.mpr inc
    have c' := sep.mpr gap
    exact ⟨(w.core anchor rfl a').mpr u,a',c',(collapse a' c').mp (tail.mpr v)⟩
end LastCode
namespace LastCode
variable {b d t B s l j m : ℕ} {z : P (b+1)} {x : P (d+1)} {y : P (t+1)}
lemma Weave.rank (w : Weave z x y B s) (a : ℕ) :
    (slots y a t).card = (slots z (s+1+a) b).card := by
  have split := w.sz.split
  have iff : ∀ i, i ∈ slots y a t ↔ s+1+i ∈ slots z (s+1+a) b := by
    intro i; rw [in_slots,in_slots]
    constructor
    · rintro ⟨ai,it,c⟩
      refine ⟨by omega,by omega,?_⟩
      intro u v au ui iv vb
      obtain ⟨r,rt,rfl⟩ : ∃ r, r < t ∧ u = s+1+r := ⟨u-(s+1),by omega,by omega⟩
      obtain ⟨k,kt,rfl⟩ : ∃ k, k < t ∧ v = s+1+k := ⟨v-(s+1),by omega,by omega⟩
      exact (w.rel kt.le rt.le).mpr (c _ _ (by omega) (by omega) (by omega) kt)
    · rintro ⟨ai,it,c⟩
      refine ⟨by omega,by omega,?_⟩
      intro r k ar ri ik kt
      exact (w.rel kt.le (by omega)).mp (c (s+1+r) (s+1+k) (by omega)
        (by omega) (by omega) (by omega))
  refine Finset.card_bij (fun i _ => s+1+i) (fun i h => (iff _).mp h)
    (fun i _ i' _ e => Nat.add_left_cancel e) ?_
  intro r hr
  have := (in_slots.mp hr).1
  have eq : s+1+(r-(s+1)) = r := by omega
  exact ⟨r-(s+1),(iff _).mpr (by rwa [eq]),eq⟩
lemma Weave.above (w : Weave z x y B s) (lo : l < B) :
    Above z (s+1+m) b (l+1) ↔ Above y m t l := by
  have split := w.sz.split
  constructor
  · intro a r mr rt
    have := a (s+1+r) (by omega) (by omega)
    have := w.small lo rt.le
    omega
  · intro a i mi ib
    obtain ⟨r,rt,rfl⟩ : ∃ r, r < t ∧ i = s+1+r := ⟨i-(s+1),by omega,by omega⟩
    have := a r (by omega) rt
    have := w.small lo rt.le
    omega
lemma Weave.maxval (w : Weave z x y B s) (pk : Peak y m) :
    atN z (s+1+m) = B+1+atN x d := by
  have a := w.sz.split
  have c := w.sz.size
  have bt := w.sz.bt
  have e : atN y m = t := Nat.succ.inj pk.2
  rw [w.last m (Nat.le_of_lt_succ pk.1),e,liftTail,if_neg (not_lt.mpr bt),
    show s+(t-B) = d by omega]
lemma Weave.peak (w : Weave z x y B s) :
    Peak z (s+1+m) ↔ Peak y m ∧ atN x d = d := by
  have split := w.sz.split
  have size := w.sz.size
  constructor
  · rintro ⟨mb,eq⟩
    have pk : Peak y m := by
      refine ⟨by omega,?_⟩
      obtain ⟨r,rt,h⟩ := onto y (show t < t+1 by omega)
      have := bound y (show m < t+1 by omega)
      by_contra! ne
      have lt := (w.rel (i:=m) (j:=r) (by omega) (by omega)).mpr (by omega)
      have := bound z (show s+1+r < b+1 by omega)
      omega
    rw [w.maxval pk] at eq
    exact ⟨pk,by omega⟩
  · rintro ⟨pk,eq⟩
    have := pk.1
    refine ⟨by omega,?_⟩
    rw [w.maxval pk,eq]; omega
lemma Weave.segment (w : Weave z x y B s) (lo : l < B) :
    Segment z b (l+1) j ↔ Segment y t l j ∧ atN x d = d := by
  have split := w.sz.split
  constructor
  · rintro ⟨r,rb,pk,a,h⟩
    have sr : s < r := by
      by_contra! u
      have := a s u (by omega)
      rw [w.zero] at this
      omega
    obtain ⟨k,kt,rfl⟩ : ∃ k, k < t ∧ r = s+1+k := ⟨r-(s+1),by omega,by omega⟩
    obtain ⟨m,e⟩ := w.peak.mp pk
    refine ⟨⟨k,kt,m,(w.above lo).mp a,?_⟩,e⟩
    rw [w.rank,← Nat.add_assoc]; exact h
  · rintro ⟨⟨k,kt,m,a,h⟩,e⟩
    refine ⟨s+1+k,by omega,w.peak.mpr ⟨m,e⟩,(w.above lo).mpr a,?_⟩
    rw [Nat.add_assoc (s+1) k 1,← w.rank]; exact h
lemma chain_iff (lo : l < B) (bt : B ≤ t) :
    Chain y B l j ↔ K y l j ∧ Asc y B ∧ Gaps y B := by
  constructor
  · rintro ⟨g,r⟩
    exact ⟨g.toK lo bt r,g.asc,g.gaps⟩
  · rintro ⟨h,a,g⟩
    refine ⟨⟨h.1,h.2.2,a,g,?_⟩,K.fullRank h⟩
    obtain ⟨m,mt,pk,ab,_⟩ := h.2.1
    intro u v uv vt hu
    by_contra! small
    have vm : v < m := by
      by_contra! mv
      have := ab v mv vt
      omega
    have tip := h.1.tip
    have uvlt : u < v := by
      by_contra! e
      have eq : u = v := by omega
      subst u; omega
    have := g u v m t uvlt vm mt (Nat.lt_succ_self t)
      hu (by omega) (by have := pk.2; omega) (by omega)
    omega
theorem Weave.factor (w : Weave z x y B s) (lo : l < B) :
    K z (l+1) j ↔ CoreOK x s ∧ Chain y B l j := by
  rw [chain_iff lo w.sz.bt]
  constructor
  · rintro ⟨left,seg,v⟩
    obtain ⟨a,eq⟩ := (w.segment lo).mp seg
    obtain ⟨vx,asc,gap,vy⟩ := (w.valid lo left).mp v
    exact ⟨⟨vx,eq,w.lay.hit,w.lay.inc⟩,⟨(w.left lo).mp left,a,vy⟩,asc,gap⟩
  · rintro ⟨⟨vx,eq,_,_⟩,⟨left,seg,vy⟩,asc,gap⟩
    have a := (w.left lo).mpr left
    exact ⟨a,(w.segment lo).mpr ⟨seg,eq⟩,(w.valid lo a).mpr ⟨vx,asc,gap,vy⟩⟩
end LastCode
namespace LastCode
variable {b t d B l s i j : ℕ} {z : P (b+1)}
def Slice (z : P (b+1)) (B s l j : ℕ) : Prop := K z (l+1) j ∧ Raw z B s
theorem slice_product (sz : Sizes b d t B s) (lo : l < B) (j : ℕ) :
    Nat.card {z : P (b+1) // Slice z B s l j} =
      cores d s * Nat.card {y : P (t+1) // Chain y B l j} := by
  unfold cores
  rw [← Nat.card_prod]
  apply cardRel (fun z xy => Weave z.val xy.1.val xy.2.val B s)
  · intro z
    obtain ⟨x,y,w⟩ := weave_read sz z.property.2
    obtain ⟨u,v⟩ := (w.factor lo).mp z.property.1
    exact ⟨(⟨x,u⟩,⟨y,v⟩),w⟩
  · rintro ⟨⟨x,g⟩,⟨y,h⟩⟩
    have lay : Layout x s := ⟨g.2.2.1,g.2.2.2⟩
    obtain ⟨z,w⟩ := weave_make sz lay y
    exact ⟨⟨z,(w.factor lo).mpr ⟨g,h⟩,w.raw⟩,w⟩
  · exact fun _ _ _ a c => Subtype.ext (Weave.unique a c)
  · intro z x y a c
    obtain ⟨u,v⟩ := Weave.factors a c
    exact Prod.ext (Subtype.ext u) (Subtype.ext v)
lemma prefix_bound (h : K z (l+1) j) (sb : s < b) (zero : atN z s = 0)
    (pre : ∀ r, r < s → B+1 ≤ atN z r) (size : b = B+1+d) : s ≤ d := by
  obtain ⟨m,mb,pk,above,_⟩ := h.2.1
  have sm : s < m := by
    by_contra! u
    have := above s u sb
    omega
  rw [← Finset.card_range s,← Finset.card_range d]
  apply Finset.card_le_card_of_injOn (fun r => atN z r - (B+1))
  · intro r hr
    have rs := Finset.mem_range.mp hr
    have := pre r rs
    have := pk.2
    have := bound z (show r < b+1 by omega)
    have := inj z (show r < b+1 by omega) pk.1
    change atN z r - (B+1) ∈ Finset.range d
    rw [Finset.mem_range]; omega
  · intro r hr k hk e
    have rs := Finset.mem_range.mp hr
    have ks := Finset.mem_range.mp hk
    have := pre r rs
    have := pre k ks
    change atN z r - (B+1) = atN z k - (B+1) at e
    exact inj z (by omega) (by omega) (by omega)
lemma band_slice (size : b = B+1+d) :
    Band z l j d ↔ ∃ a, a < d ∧ Slice z B (a+1) l j := by
  constructor
  · rintro ⟨h,s,pos,sb,zero,r,rs,e,le⟩
    have eq : atN z r = B+1 := by omega
    have pre : ∀ u, u < s → B+1 ≤ atN z u := fun u us => eq ▸ le u us
    have sd := prefix_bound h sb zero pre size
    cases s with
    | zero => omega
    | succ a => exact ⟨a,by omega,h,pre,⟨r,rs,eq⟩,zero⟩
  · rintro ⟨a,ad,h,pre,⟨u,ua,e⟩,zero⟩
    exact ⟨h,a+1,by omega,by omega,zero,u,ua,by omega,fun v va => by rw [e]; exact pre v va⟩
theorem band_product (i l j d : ℕ) (di : d ≤ i) :
    bandCount i l j d =
      ∑ a ∈ Finset.range d, cores d (a+1) * tails (l+1+(i-d)) l (d-(a+1)) j := by
  let B := l+1+(i-d)
  have size : l+1+i+1 = B+1+d := by unfold B; omega
  have lo : l < B := by unfold B; omega
  unfold bandCount
  rw [count_partition _ (fun a p => a < d ∧ Slice p B (a+1) l j) d
    (by
      intro p
      rw [band_slice size]
      exact exists_congr fun a => by simp only [and_self_left])
    (by
      rintro p a c ⟨ad,_,u⟩ ⟨cd,_,v⟩
      have eq := inj p (show a+1 < l+1+i+1+1 by omega)
        (show c+1 < l+1+i+1+1 by omega) (u.zero.trans v.zero.symm)
      omega)]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ad := Finset.mem_range.mp ha
  have sz : Sizes (l+1+i+1) d (B+(d-(a+1))) B (a+1) :=
    ⟨by omega,size,by omega⟩
  exact Eq.trans (Nat.card_congr (Equiv.subtypeEquivRight fun _ => and_iff_right ad))
    (slice_product sz lo j)
end LastCode
namespace LastCode
theorem finite_first : FiniteFirst := by
  intro i l j d _ di
  rw [band_product i l j d di]
  simp only [tail_formula,expand,weight,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.range d)]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a ha => ?_
  have := Finset.mem_range.mp ha
  have m : mult (d-(a+1)) t = multiplicity d (a+1) t := by
    unfold mult multiplicity
    simp only [show d-(a+1) = 0 ↔ d = a+1 by omega]
  rw [m,mul_assoc]
theorem first_low : FirstLow := first_of_finite finite_first
theorem H1 : H1Spec := H1_of_finite finite_first
open PowerSeries SkewRecurrences in
theorem geometric_law :
    ∃ Y Z : S, HS * Y = HS - FS ∧ FS * Z = HS ∧
      (∀ j l, KS j l = FS * Y^j * Z^l) ∧ (∀ j, BS j = Y^j) :=
  separate first_low
end LastCode
noncomputable section
namespace LastCode
open PowerSeries SkewRecurrences
open SkewSlots (top bot J Allowed)
variable {n b j : ℕ}
lemma Ins.allShift {p : P b} {q : P (b+1)} (h : Ins 0 0 p q) (m : ℕ) :
    (slots p (m+1) b).card = (slots q (m+1+1) (b+1)).card := by
  have iff : ∀ i, i ∈ slots p (m+1) b ↔ i+1 ∈ slots q (m+1+1) (b+1) := by
    intro i
    rw [in_slots,in_slots]
    constructor
    · rintro ⟨mi,ib,s⟩
      refine ⟨by omega,by omega,?_⟩
      intro u v um ui iv vb
      cases u with
      | zero => omega
      | succ u =>
        cases v with
        | zero => omega
        | succ v =>
          rw [h.front (by omega),h.front (by omega)]
          exact Nat.succ_lt_succ (s u v (by omega) (by omega) (by omega) (by omega))
    · rintro ⟨mi,ib,s⟩
      refine ⟨by omega,by omega,?_⟩
      intro u v mu ui iv vb
      have e := s (u+1) (v+1) (by omega) (by omega) (by omega) (by omega)
      rw [h.front (by omega),h.front (by omega)] at e
      omega
  refine Finset.card_bij (fun i _ => i+1) (fun i hi => (iff i).mp hi)
    (fun i _ j _ eq => by omega) ?_
  intro i hi
  cases i with
  | zero => have := (in_slots.mp hi).1; omega
  | succ i => exact ⟨i,(iff i).mpr hi,rfl⟩
def Free (q : P (n+1)) (j : ℕ) := Valid q ∧ Nat.card (Allowed q) = j+1
def inside (n j : ℕ) := Nat.card {q : P (n+1+1) //
  (Free q j ∧ atN q 0 ≠ 0) ∧ atN q (n+1) ≠ 0}
def DS (j : ℕ) : S := mk fun n => (inside n j : ℤ)
lemma bot_eq {q : P (n+1)} {i : ℕ} (hi : i < n+1) (e : atN q i = 0) :
    (bot q).val = i := inj q (bot q).isLt hi (by rw [e]; simp [readFin,bot])
theorem leftMin (n j : ℕ) :
    cCount (n+1) j false =
      Nat.card {q : P (n+1+1) // Free q j ∧ atN q 0 = 0} := by
  apply countIns (Nat.zero_le _) (Nat.zero_le _) _ _ (fun _ h => h.2)
  intro p q h
  have hp := at_top p
  have hq : Peak q ((top p).val+1) :=
    ⟨by omega,by rw [h.front hp.1,hp.2]⟩
  have eq := peak_eq hq
  have low := bot_eq (by omega) h.fresh
  have s := h.allShift (top p).val
  rw [slot_J,eq,slot_J] at s
  have t : bot q ≤ top q := by rw [Fin.le_def]; omega
  rw [class_false,Free,SkewSlots.keptAll q t,← s,h.validFront,h.fresh]
  simp
theorem rightMin (n j : ℕ) :
    cCount (n+1) j false =
      Nat.card {q : P (n+1+1) // (Free q j ∧ atN q 0 ≠ 0) ∧ atN q (n+1) = 0} := by
  apply countIns le_rfl (Nat.zero_le _) _ _ (fun _ h => h.2)
  intro p q h
  have raised : ∀ i, i < n+1 → atN q i = atN p i + 1 := fun i hi => by
    rw [h.last hi]; simp [up]
  have hp := at_top p
  have hq : Peak q (top p).val :=
    ⟨by omega,by rw [raised _ hp.1,hp.2]⟩
  have eq := peak_eq hq
  have low := bot_eq (by omega) h.fresh
  have t : top q < bot q := by rw [Fin.lt_def]; omega
  have s : J q = J p + 1 := by
    rw [← slot_J q,← eq,slots_terminal q hp.1,h.slotsEnd,slot_J]
    intro r _ rb
    rw [h.fresh,raised r rb]; omega
  rw [class_false,Free,SkewSlots.lostOne q t,s,h.validEnd (Or.inl (by omega)),
    h.fresh,raised 0 (by omega)]
  simp
theorem min_partition (n j : ℕ) :
    Nat.card {q : P (n+1+1) // Free q j} =
      inside n j + 2 * cCount (n+1) j false := by
  rw [count_cases _ (fun q => atN q 0 = 0),← leftMin,
    count_cases _ (fun q => atN q (n+1) = 0),← rightMin]
  unfold inside
  simp only [ne_eq]; omega
lemma effective (n j : ℕ) :
    coeff n (CS false j - BS j + BS (j+1)) =
    (Nat.card {q : P (n+1) // Valid q ∧ 0 < n ∧ Nat.card (Allowed q) = j+1} : ℤ) := by
  rw [SkewSlots.distribution (n:=n) Valid j,map_add,map_sub,c_B,c_B,CS,
    coeff_mk,coeff_mk,coeff_mk]
  have e : cCount (n+1) j false = Nat.card {q : P (n+1) // Valid q ∧ J q = j} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun _ => class_false)
  rw [e]
theorem interior_law (j : ℕ) :
    X * (DS j + 2 * CS false j) = CS false j - BS j + BS (j+1) := by
  ext n
  rw [effective]
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul,two_mul,map_add,map_add,DS,CS,coeff_mk,coeff_mk]
    simp only [Nat.succ_pos,true_and]
    change _ = (Nat.card {q : P (n+1+1) // Free q j} : ℤ)
    rw [min_partition,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,two_mul]
end LastCode
end
noncomputable section
namespace LastCode
open PowerSeries SkewRecurrences
lemma series_cancel {f g : S} (h : X * f = X * g) : f = g := by
  ext n
  have e := congrArg (coeff (n+1)) h
  rwa [coeff_succ_X_mul,coeff_succ_X_mul] at e
theorem tail_separation :
    ∃ Y Z : S, HS * Y = HS - FS ∧ FS * Z = HS ∧
    (∀ j l, KS j l = FS * Y^j * Z^l) ∧
    (∀ j, CS false j = FS * Y^j) ∧ (∀ j, DS j = DS 0 * Y^j) := by
  obtain ⟨Y,Z,h,z,k,b⟩ := geometric_law
  have a : ∀ j, CS false j = FS * Y^j := by
    intro j
    simpa only [ks_zero,pow_zero,mul_one] using k j 0
  refine ⟨Y,Z,h,z,k,a,fun j => ?_⟩
  have e := interior_law j
  have f := interior_law 0
  rw [a,b,b,pow_succ] at e
  simp only [a,b,pow_zero,mul_one] at f
  apply series_cancel
  calc
    _ = X * (DS j + 2 * (FS * Y^j)) - 2 * X * FS * Y^j := by ring
    _ = (X * (DS 0 + 2 * FS)) * Y^j - 2 * X * FS * Y^j := by rw [e,f]; ring
    _ = _ := by ring
theorem k_pascal (l i j : ℕ) :
    kCount (l+1+1+i) (l+1) j =
      kCount (l+1+i) l j + kCount (l+1+1+i) (l+1) (j+1) := by
  obtain ⟨Y,Z,h,z,k,_⟩ := geometric_law
  have e : KS j (l+1) = KS j l + KS (j+1) (l+1) := by
    rw [k,k,k,pow_succ,pow_succ]
    calc
      _ = (FS*Z)*Y^j*Z^l := by ring
      _ = (FS + HS*Y)*Y^j*Z^l := by rw [z,h]; ring
      _ = _ := by rw [← z]; ring
  have t := congrArg (coeff i) e
  simp only [KS,map_add,coeff_mk] at t
  exact_mod_cast t
theorem mark_low (l i c j : ℕ) :
    tails (l+1+i) l c j = kCount (l+c+1+i) (l+c) j := by
  induction c generalizing j with
  | zero =>
    unfold tails
    exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => chain_zero (by omega))
  | succ c ih =>
    suffices aux : ∀ n r : ℕ, i < r+n →
        tails (l+1+i) l (c+1) r = kCount (l+c+1+1+i) (l+c+1) r from
      aux (i+1) j (by omega)
    intro n
    induction n with
    | zero =>
      intro r hr
      rw [tail_formula,expand_zero (by omega),k_out (by omega)]
    | succ n recu =>
      intro r hr
      rw [tail_step (by omega),ih,recu (r+1) (by omega),k_pascal (l+c) i r]
theorem binomial_k (l i c j : ℕ) :
    kCount (l+c+1+i) (l+c) j =
      ∑ t ∈ Finset.range (i+1), mult c t * kCount (l+1+i) l (j+t) := by
  rw [← mark_low,tail_formula]; rfl
def mixRow (a : ℕ → S) (w : ℕ → ℕ) : S :=
  mk fun n => ∑ j ∈ Finset.range (n+1), (w j : ℤ) * coeff n (a j)
theorem ordinary_mix (c : ℕ) :
    mixRow (CS false) (mult c) = KS 0 c := by
  ext n
  have e := binomial_k 0 n c 0
  simp only [zero_add,k_zero,add_comm 1 n] at e
  simp only [mixRow,CS,KS,coeff_mk,e,Nat.cast_sum,Nat.cast_mul]
end LastCode
end
noncomputable section
namespace LastCode
open PowerSeries SkewRecurrences
lemma fsUnit : IsUnit FS := by
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  rw [borders.2.2.1,map_add,map_one,map_mul,constantCoeff_X,zero_mul,add_zero]
  exact isUnit_one
lemma ordinary_order (n j : ℕ) (h : n < j) : coeff n (CS false j) = 0 := by
  rw [← ks_zero,KS,coeff_mk,k_out (l:=0) h,Nat.cast_zero]
theorem tail_ratio :
    ∃ U : S, (∀ j, DS j = U * CS false j) ∧
      HS * (X * (U+2)) = HS-1 := by
  obtain ⟨Y,Z,h,z,k,a,d⟩ := tail_separation
  obtain ⟨U,u⟩ := (show FS ∣ DS 0 from fsUnit.dvd)
  have r : ∀ j, DS j = U * CS false j := by
    intro j
    rw [d,u,a]; ring
  refine ⟨U,r,?_⟩
  have f : CS false 0 = FS := by rw [a,pow_zero,mul_one]
  have g := interior_law 0
  have b : BS 1 = Y := by
    exact by
      obtain ⟨y,_,_,_,ky,by'⟩ := geometric_law
      have e := ky 1 0
      rw [ks_zero,pow_zero,mul_one,pow_one,a,pow_one] at e
      rw [by',pow_one,← fsUnit.mul_right_inj.mp e]
  rw [r,f,b,borders.2.2.2] at g
  apply fsUnit.mul_left_inj.mp
  calc
    _ = HS * (X * (U * FS + 2 * FS)) := by ring
    _ = HS * (FS-1) + HS * Y := by rw [g,mul_add]
    _ = _ := by rw [h]; ring
lemma ratio_order {a : ℕ → S} (ha : ∀ n j, n < j → coeff n (a j) = 0)
    (U : S) (n j : ℕ) (h : n < j) : coeff n (U * a j) = 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i k => coeff i U * coeff k (a j))]
  exact Finset.sum_eq_zero fun i _ => by rw [ha _ _ (by omega),mul_zero]
lemma mix_coeff {a : ℕ → S} (ha : ∀ n j, n < j → coeff n (a j) = 0)
    (w : ℕ → ℕ) {n N : ℕ} (hn : n < N) :
    coeff n (mixRow a w) = ∑ j ∈ Finset.range N, (w j : ℤ) * coeff n (a j) := by
  rw [mixRow,coeff_mk]
  apply Finset.sum_subset (Finset.range_mono hn)
  intro j _ h
  rw [Finset.mem_range] at h
  rw [ha _ _ (by omega),mul_zero]
theorem mix_ratio {U : S} (r : ∀ j, DS j = U * CS false j) (w : ℕ → ℕ) :
    mixRow DS w = U * mixRow (CS false) w := by
  ext n
  rw [mixRow,coeff_mk,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i k => coeff i U * coeff k (mixRow (CS false) w))]
  have h : ∀ i, coeff (n-i) (mixRow (CS false) w) =
      ∑ j ∈ Finset.range (n+1), (w j : ℤ) * coeff (n-i) (CS false j) :=
    fun i => mix_coeff ordinary_order w (by omega)
  simp only [h,Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.range (n+1)) (t := Finset.range (n+1))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [r,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x k => coeff x U * coeff k (CS false i)),Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
end LastCode
end
noncomputable section
namespace LastCode
open PowerSeries SkewRecurrences
open OMA.S_oeis_a022558 (AvoidsPattern)
def rows (a : ℕ → ℕ → ℕ) (w : ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ d ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n-d+1), w d j * a (n-d) j
def ordinary (n j : ℕ) := cCount (n+1) j false
def kernelOf (w : ℕ → ℕ → ℕ) (j : ℕ) : S := mk fun d => (w d j : ℤ)
lemma summation (a : ℕ → ℕ → ℕ) (A : ℕ → S)
    (eq : ∀ n j, coeff n (A j) = (a n j : ℤ))
    (van : ∀ n j, n < j → coeff n (A j) = 0)
    (w : ℕ → ℕ → ℕ) (N : ℕ) :
    ∃ u : S, mk (fun n => (rows a w n : ℤ)) =
      (∑ j ∈ Finset.range N, kernelOf w j * A j) + X^N*u := by
  suffices h : X^N ∣ mk (fun n => (rows a w n : ℤ)) -
      ∑ j ∈ Finset.range N, kernelOf w j * A j by
    obtain ⟨u,e⟩ := h
    exact ⟨u,sub_eq_iff_eq_add'.mp e⟩
  rw [X_pow_dvd_iff]
  intro n hn
  rw [map_sub,coeff_mk,map_sum,sub_eq_zero]
  have conv (j : ℕ) : coeff n (kernelOf w j * A j) =
      ∑ d ∈ Finset.range (n+1), (w d j : ℤ) * coeff (n-d) (A j) := by
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun d t => coeff d (kernelOf w j) * coeff t (A j))]
    simp only [kernelOf,coeff_mk]
  simp only [conv,rows,Nat.cast_sum,Nat.cast_mul]
  rw [Finset.sum_comm (s := Finset.range N)]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← mix_coeff van (w d) (show n-d < N by omega)]
  simp only [mixRow,coeff_mk,eq]
def H2 : Prop :=
  let C₀ := fun (n : ℕ) (p : Equiv.Perm (Fin n)) =>
    AvoidsPattern p ![2,1,4,3] ∧ AvoidsPattern p ![4,1,5,2,6,3]
  let J := fun (n : ℕ) (p : Equiv.Perm (Fin (n+1))) =>
    Nat.card {i : Fin (n+1) // p.symm (Fin.last n) < i ∧
      ∀ u v, p.symm (Fin.last n) < u → u < i → i ≤ v → p v < p u}
  let A := fun (j : ℕ) => mk fun n =>
    (Nat.card {p : Equiv.Perm (Fin (n+1)) // C₀ _ p ∧ J n p = j} : ℤ)
  let B := fun (j : ℕ) => mk fun n =>
    (Nat.card {p : Equiv.Perm (Fin (n+1)) // C₀ _ p ∧ J n p = j ∧
      p.symm (Fin.last n) ≤ p.symm 0} : ℤ)
  ∀ E : ℕ → ℕ → ℕ → ℤ,
    (∀ k m w, E k m w = (Nat.card {p : Equiv.Perm (Fin (k+1+m)) //
      AvoidsPattern p ![2,1,4,3] ∧ AvoidsPattern p ![4,1,5,2,6,3] ∧ (∀ i : Fin (k+1+m), i.val = k+m → (p i).val = k) ∧
      (∀ i j, i < j → (p i).val < k → (p j).val < k → p i < p j) ∧
      (∀ i j : Fin (k+1+m), j.val = i.val+1 → (p i).val < k → k ≤ (p j).val) ∧
      (∀ i : Fin (k+1+m), i.val = 0 → k ≤ (p i).val) ∧
      (∀ i : Fin (k+1+m), i.val+2 = k+1+m → k ≤ (p i).val) ∧
      w ≤ k+1+m ∧ ∀ i j : Fin (k+1+m), i < j → j.val < w → p i < p j} : ℤ)) →
    ∀ k w N : ℕ,
      let e := fun r => mk fun n => E r (n+1) w
      ∃ (r : ℕ → PowerSeries ℤ) (u v : PowerSeries ℤ),
        e (k+1) = (∑ j ∈ Finset.range N, r j * A j) + X^N * u ∧
        X * (e (k+2) + 2 * e (k+1)) =
          (∑ j ∈ Finset.range N, r j * (A j - B j + B (j+1))) + X^N * v
def FinitePair : Prop :=
  ∀ E : ℕ → ℕ → ℕ → ℤ,
    (∀ k m w, E k m w = (Nat.card {p : Equiv.Perm (Fin (k+1+m)) //
      AvoidsPattern p ![2,1,4,3] ∧ AvoidsPattern p ![4,1,5,2,6,3] ∧ (∀ i : Fin (k+1+m), i.val = k+m → (p i).val = k) ∧
      (∀ i j, i < j → (p i).val < k → (p j).val < k → p i < p j) ∧
      (∀ i j : Fin (k+1+m), j.val = i.val+1 → (p i).val < k → k ≤ (p j).val) ∧
      (∀ i : Fin (k+1+m), i.val = 0 → k ≤ (p i).val) ∧
      (∀ i : Fin (k+1+m), i.val+2 = k+1+m → k ≤ (p i).val) ∧
      w ≤ k+1+m ∧ ∀ i j : Fin (k+1+m), i < j → j.val < w → p i < p j} : ℤ)) →
    ∀ k w : ℕ, ∃ R : ℕ → ℕ → ℕ, ∀ n,
      E (k+1) (n+1) w = (rows ordinary R n : ℤ) ∧
      E (k+2) (n+1) w = (rows inside R n : ℤ)
theorem H2_of_finite_pair (pair : FinitePair) : H2 := by
  intro E e k w N
  obtain ⟨R,h⟩ := pair E e k w
  obtain ⟨U,r,_⟩ := tail_ratio
  have van : ∀ n j, n < j → coeff n (DS j) = 0 := by
    intro n j hj
    rw [r]; exact ratio_order ordinary_order U n j hj
  obtain ⟨u,p⟩ := summation ordinary (CS false)
    (fun n j => by rw [CS,coeff_mk]; rfl) ordinary_order R N
  obtain ⟨v,q⟩ := summation inside DS (fun n j => by rw [DS,coeff_mk]) van R N
  let A := fun (j : ℕ) => mk fun n =>
    (Nat.card {p : P (n+1) // Valid p ∧ SkewSlots.J p = j} : ℤ)
  have a : A = CS false := by
    funext j
    ext n
    rw [CS]
    simp only [A,coeff_mk]
    congr 1
    exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => class_false.symm)
  let B := fun (j : ℕ) => mk fun n =>
    (Nat.card {p : P (n+1) // Valid p ∧ SkewSlots.J p = j ∧
       SkewSlots.top p ≤ SkewSlots.bot p} : ℤ)
  have b : B = BS := funext fun j => (c_B j).symm
  refine ⟨kernelOf R,u,X*(v+2*u),?_,?_⟩
  · change mk (fun n => E (k+1) (n+1) w) = (∑ j ∈ Finset.range N, kernelOf R j * A j) + _
    rw [a,funext (fun n => (h n).1),p]
  · change X * (mk (fun n => E (k+2) (n+1) w) + 2 * mk (fun n => E (k+1) (n+1) w)) =
      (∑ j ∈ Finset.range N, kernelOf R j * (A j - B j + B (j+1))) + _
    rw [a,b,funext (fun n => (h n).1),funext (fun n => (h n).2),p,q]
    have s : (∑ j ∈ Finset.range N, kernelOf R j * (CS false j - BS j + BS (j+1))) =
        X * ((∑ j ∈ Finset.range N, kernelOf R j * DS j) +
        2 * ∑ j ∈ Finset.range N, kernelOf R j * CS false j) := by
      rw [Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← interior_law]; ring
    rw [s]; ring
end LastCode
end
noncomputable section
namespace LastCode
variable {b B l j i m : ℕ} {p : P (b+1)} {q : P (b+1+1)}
structure Pinned (x : P (b+1)) (B l : ℕ) : Prop where
  left : Left x l
  good : Valid x
  asc : Asc x B
  gaps : Gaps x B
  firstHigh : l < atN x 0
  lastHigh : l < atN x (b-1)
def PinChain (x : P (b+1)) (B l j : ℕ) := Pinned x B l ∧ WithRank x j
lemma Ins.delPinned (h : Ins i (b+1) p q) (lo : l < B) (hi : B ≤ b)
    (g : Pinned q B l) : Pinned p B l ∧ ∀ m, Peak p m → Cut p (m+1) (b+1) i := by
  have ib : i ≤ b := by
    have := h.ab
    by_contra! e
    have eq : i = b+1 := by omega
    have f := h.fresh
    rw [eq,g.left.tip] at f
    omega
  have before : ∀ u, u < b+1 → B ≤ atN p u → u < i := by
    intro u ub hu
    by_contra! iu
    have le := bound p ub
    have r := h.maxRight iu ub
    have f := h.fresh
    have := g.asc i (u+1) (by omega) (by omega) (by omega) (by omega)
    omega
  have asc : Asc p B := by
    intro u v uv vb hu hv
    have vi := before v vb hv
    rw [← h.maxLeft vi] at hv ⊢
    rw [← h.maxLeft (show u < i by omega)] at hu ⊢
    exact g.asc u v uv (by omega) hu hv
  refine ⟨⟨⟨?_,?_⟩,h.maxRestrict g.good,asc,?_,?_,?_⟩,?_⟩
  · rw [← h.maxRight ib (by omega),g.left.tip]
  · intro u v uv vb ul vl
    rw [← h.maxOld (show u < b+1 by omega)] at ul ⊢
    rw [← h.maxOld (show v < b+1 by omega)] at vl ⊢
    exact g.left.ord _ _ (up_mono i uv) (up_bd i vb) ul vl
  · intro u v w z uv vw wz zb hu hv hw hz
    have e := h.maxOld (show u < b+1 by omega)
    have f := h.maxOld (show v < b+1 by omega)
    have k := h.maxOld (show w < b+1 by omega)
    have r := h.maxOld zb
    rw [← e] at hu
    rw [← f] at hv ⊢
    rw [← k] at hw
    rw [← r] at hz ⊢
    exact g.gaps _ _ _ _ (up_mono i uv) (up_mono i vw) (up_mono i wz) (up_bd i zb) hu hv hw hz
  · obtain ⟨m,pk⟩ := peak_exists p
    have := pk.2
    have mi := before m pk.1 (by omega)
    rw [← h.maxLeft (show 0 < i by omega)]
    exact g.firstHigh
  · obtain ⟨m,pk⟩ := peak_exists p
    have := pk.2
    have mi := before m pk.1 (by omega)
    by_cases e : i = b
    · subst i
      by_cases u : m = b-1
      · rw [← u]; omega
      have f := g.gaps m (b-1) b (b+1) (by omega) (by omega) (by omega)
        (by omega) (by rw [h.maxLeft mi]; omega)
        (by rw [h.maxLeft (by omega)]; exact asc.small pk hi (by omega) (by omega))
        (by rw [h.fresh]; omega) (by rw [g.left.tip]; omega)
      rwa [g.left.tip,h.maxLeft (by omega)] at f
    · rw [← h.maxRight (show i ≤ b-1 by omega) (by omega),Nat.sub_add_cancel (by omega)]
      simpa using g.lastHigh
  · intro m pk
    have pm := pk.2
    have mi := before m pk.1 (by omega)
    refine ⟨mi,by omega,?_⟩
    intro u v mu ui iv vb
    have su := asc.small pk hi (show m < u by omega) (by omega)
    have sv := asc.small pk hi (show m < v by omega) vb
    have r := g.gaps m u i (v+1) mu ui (by omega) (by omega)
      (by rw [h.maxLeft mi]; omega) (by rw [h.maxLeft ui]; omega)
      (by rw [h.fresh]; omega) (by rw [h.maxRight iv vb]; omega)
    rwa [h.maxLeft ui,h.maxRight iv vb] at r
lemma Ins.addPinned (h : Ins i (b+1) p q) (lo : l < B) (hi : B ≤ b)
    (g : Pinned p B l) (pk : Peak p m) (cut : Cut p (m+1) (b+1) i) : Pinned q B l := by
  have ⟨mi,ib,sep⟩ := cut
  have ib' : i ≤ b := by omega
  have pm := pk.2
  have fresh := h.fresh
  have low : ∀ v, i < v → v < b+1+1 → atN q v < B := by
    intro v iv vb
    cases v with
    | zero => omega
    | succ v =>
      rw [h.maxRight (by omega) (by omega)]
      exact g.asc.small pk hi (by omega) (by omega)
  have near : ∀ v, v < b+1+1 → B ≤ atN q v → v ≤ i := by
    intro v vb big
    by_contra! gt
    have := low v gt vb
    omega
  have away : ∀ v, atN q v < B → v ≠ i := by
    intro v small e; subst v; omega
  refine ⟨⟨by rw [h.maxRight ib' (by omega),g.left.tip],?_⟩,
    (h.maxValid pk (Or.inr cut)).mp g.good,?_,?_,?_,?_⟩
  · intro u v uv vb ul vl
    have nu := away u (by omega)
    have nv := away v (by omega)
    rw [h.maxDown (by omega) nu] at ul ⊢
    rw [h.maxDown (by omega) nv] at vl ⊢
    exact g.left.ord _ _ (down_lt uv nu nv) (down_bd ib' vb nv) ul vl
  · intro u v uv vb hu hv
    have vi := near v vb hv
    rw [h.maxLeft (show u < i by omega)] at hu ⊢
    rcases vi.eq_or_lt with e|lt
    · subst v
      rw [fresh]
      exact bound p (by omega)
    · rw [h.maxLeft lt] at hv ⊢
      exact g.asc u v uv (by omega) hu hv
  · intro u v w z uv vw wz zb hu hv hw hz
    have wi := near w (by omega) hw
    have nz := away z hz
    rw [h.maxLeft (show v < i by omega)] at hv ⊢
    rw [h.maxLeft (show u < i by omega)] at hu
    rw [h.maxDown zb nz] at hz ⊢
    have zb' := down_bd h.ab zb nz
    rcases wi.eq_or_lt with e|lt
    · subst w
      have iz : i ≤ down i z := by unfold down; split <;> omega
      rcases lt_or_ge v m with vm|vm
      · exact g.gaps u v m _ uv vm (by omega) zb' hu hv (by omega) hz
      · have mv : m < v := by
          by_contra! e
          have eq : v = m := by omega
          subst v; omega
        exact sep _ _ mv vw iz zb'
    · rw [h.maxLeft lt] at hw
      have wz' : w < down i z := by unfold down; split <;> omega
      exact g.gaps u v w _ uv vw wz' zb' hu hv hw hz
  · rw [h.maxLeft (by omega)]; exact g.firstHigh
  · rw [Nat.add_sub_cancel]
    by_cases e : i = b
    · subst i; omega
    have f := h.maxRight (show i ≤ b-1 by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at f
    rw [f]; exact g.lastHigh
def Prep (p : P (b+1)) (B l j : ℕ) :=
  Pinned p B l ∧ ∃ m, Peak p m ∧ j+1 ≤ (slots p (m+1) (b+1)).card
lemma prep_add (lo : l < B) (hi : B ≤ b) (h : Prep p B l j) :
    ∃ q, PinChain q B l j ∧ AddLast p q j := by
  obtain ⟨g,m,pk,hr⟩ := h
  obtain ⟨i,⟨cut,sz⟩,_⟩ := rankedCut p _ _ (j+1) hr
  have c : Cut p (m+1) (b+1) i := by
    rcases cut with eq|c
    · have e : slots p i (b+1) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro t ht
        obtain ⟨_,_,_⟩ := in_slots.mp ht
        omega
      simp [e] at sz
    exact c
  obtain ⟨q,a⟩ := makeIns c.2.1.le le_rfl p
  exact ⟨q,⟨a.addPinned lo hi g pk c,i,AddLast.peak a,a.maxSize.trans sz⟩,m,i,pk,c,a,sz⟩
lemma pindel (lo : l < B) (hi : B ≤ b) (h : PinChain q B l j) :
    ∃ p, Prep p B l j ∧ AddLast p q j := by
  obtain ⟨g,i,pk,sz⟩ := h
  obtain ⟨p,a⟩ := removeIns (Nat.le_of_lt_succ pk.1) le_rfl (Nat.succ.inj pk.2)
  obtain ⟨mp,c⟩ := a.delPinned lo hi g
  obtain ⟨m,t⟩ := peak_exists p
  have eq := a.maxSize.symm.trans sz
  have sub := (show Stop p (m+1) (b+1) i from Or.inr (c m t)).sub
  exact ⟨p,⟨mp,m,t,eq ▸ Finset.card_le_card sub⟩,m,i,t,c m t,a,eq⟩
theorem pinstep_card (lo : l < B) (hi : B ≤ b) (j : ℕ) :
    Nat.card {p : P (b+1) // Prep p B l j} =
    Nat.card {q : P (b+1+1) // PinChain q B l j} := by
  apply cardRel (fun p q => AddLast p.val q.val j)
  · intro p
    obtain ⟨q,h,a⟩ := prep_add lo hi p.property
    exact ⟨⟨q,h⟩,a⟩
  · intro q
    obtain ⟨p,h,a⟩ := pindel lo hi q.property
    exact ⟨⟨p,h⟩,a⟩
  · exact fun _ _ _ h g => Subtype.ext (AddLast.old_unique h g)
  · exact fun _ _ _ h g => Subtype.ext (AddLast.new_unique h g)
lemma prep_rank (g : Pinned p B l) (pk : Peak p j) (s : ℕ) :
    Prep p B l s ↔ s+1 ≤ (slots p (j+1) (b+1)).card := by
  refine ⟨?_,fun e => ⟨g,j,pk,e⟩⟩
  rintro ⟨_,m,t,h⟩
  rwa [peak_unique t pk] at h
lemma prep_exact (j : ℕ) :
    (Prep p B l j ∧ WithRank p j) ↔ PinChain p B l j := by
  refine ⟨fun h => ⟨h.1.1,h.2⟩,?_⟩
  rintro ⟨g,r⟩
  obtain ⟨m,t,e⟩ := r
  exact ⟨⟨g,m,t,e.ge⟩,m,t,e⟩
lemma prep_rest (j : ℕ) :
    (Prep p B l j ∧ ¬ WithRank p j) ↔ Prep p B l (j+1) := by
  constructor
  · rintro ⟨⟨g,m,t,e⟩,ne⟩
    have z : (slots p (m+1) (b+1)).card ≠ j+1 := fun u => ne ⟨m,t,u⟩
    exact ⟨g,m,t,by omega⟩
  · rintro ⟨g,m,t,e⟩
    refine ⟨⟨g,m,t,by omega⟩,?_⟩
    rintro ⟨r,tr,u⟩
    rw [peak_unique tr t] at u
    omega
def pinCount (B l c j : ℕ) := Nat.card {p : P (B+c+1) // PinChain p B l j}
theorem pin_step (lo : l < B) (c j : ℕ) :
    pinCount B l (c+1) j = pinCount B l c j + pinCount B l (c+1) (j+1) := by
  unfold pinCount
  rw [← Nat.add_assoc B c 1,← pinstep_card lo (Nat.le_add_right B c),
      ← pinstep_card lo (Nat.le_add_right B c) (j+1), count_cases _ (fun p => WithRank p j)]
  congr 1
  · exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ => prep_exact j))
  · exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ => prep_rest j))
lemma pin_none (h : b < j) : Nat.card {p : P (b+1) // PinChain p B l j} = 0 := by
  have : IsEmpty {p : P (b+1) // PinChain p B l j} := by
    constructor
    rintro ⟨p,_,m,_,eq⟩
    have := slot_bound (m:=m) p
    omega
  exact Nat.card_of_isEmpty
end LastCode
end
noncomputable section
namespace LastCode
open PowerSeries SkewRecurrences
open SkewSlots (top bot Allowed J)
variable {n b l j : ℕ}
lemma oneMark {q : P (b+1)} (lo : l ≤ 1) (tip : atN q b = l) :
    Pinned q b l ↔ Valid q ∧ l < atN q 0 ∧ l < atN q (b-1) := by
  refine ⟨fun g => ⟨g.good,g.firstHigh,g.lastHigh⟩,?_⟩
  rintro ⟨ok,u,v⟩
  have one : ∀ i k, i < k → k < b+1 → b ≤ atN q i → b ≤ atN q k → False := by
    intro i k ik kb a c
    have := bound q kb
    have := bound q (show i < b+1 by omega)
    have := inj q (show i < b+1 by omega) kb (by omega)
    omega
  refine ⟨⟨tip,?_⟩,ok,fun i k ik kb a c => (one i k ik kb a c).elim,?_,u,v⟩
  · intro i k ik kb a c
    have d := fun e => inj q (show i < b+1 by omega) (show b < b+1 by omega) e
    have f := fun e => inj q (show k < b+1 by omega) (show b < b+1 by omega) e
    have g := fun e => inj q (show i < b+1 by omega) (show k < b+1 by omega) e
    by_contra h
    have e : atN q i ≠ atN q b := fun r => by have := d r; omega
    have e' : atN q k ≠ atN q b := fun r => by have := f r; omega
    have e'' := g (by omega)
    omega
  · intro i k r s ik kr rs sb a _ c _
    exact (one i r (by omega) (by omega) a c).elim
lemma pin_base (n j : ℕ) : pinCount (n+1) 0 0 j = ordinary n j := by
  unfold ordinary
  rw [← k_zero]
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight fun p => ?_
  change PinChain p (n+1) 0 j ↔ K p 0 j
  constructor
  · rintro ⟨g,h⟩
    have every : ∀ i, i < n+1 → 0 < atN p i := by
      intro i hi
      by_contra! z
      have := inj p (show i < n+1+1 by omega) (show n+1 < n+1+1 by omega)
        (by rw [g.left.tip]; omega)
      omega
    exact (chain_zero (by omega)).mp
      ⟨⟨g.left,g.good,g.asc,g.gaps,fun _ v _ vb _ => every v vb⟩,h⟩
  · intro h
    have g := ((chain_zero (by omega)).mpr h).1
    have every : ∀ i, i < n+1 → 0 < atN p i := by
      intro i hi
      by_contra! z
      have := inj p (show i < n+1+1 by omega) (show n+1 < n+1+1 by omega)
        (by rw [g.left.tip]; omega)
      omega
    exact ⟨⟨g.left,g.good,g.asc,g.gaps,every 0 (by omega),every _ (by omega)⟩,h.fullRank⟩
lemma Ins.truncated {p : P b} {q : P (b+1)} (h : Ins b 1 p q) (a : ℕ) :
    slots q a b = slots p a b := by
  ext i
  rw [in_slots,in_slots]
  unfold Cut
  refine and_congr_right fun _ => and_congr_right fun upper =>
    forall_congr' fun u => forall_congr' fun w => imp_congr_right fun _ =>
    imp_congr_right fun ui => imp_congr_right fun _ => imp_congr_right fun wn => ?_
  rw [h.last wn,h.last (by omega)]
  exact (up_mono 1).lt_iff_lt
lemma Ins.legal_count {p : P (n+1)} {q : P (n+1+1)} (h : Ins (n+1) 1 p q) :
    (slots q ((top p).val+1) (n+1+1)).card = Nat.card (Allowed p) := by
  have z : atN p (bot p).val = 0 := by simp [readFin,bot]
  have low : atN q (bot p).val = 0 := by rw [h.last (bot p).isLt,z]; rfl
  have pos : ∀ u, u < n+1 → u ≠ (bot p).val → 1 < atN q u := by
    intro u ub ne
    have d : atN p u ≠ 0 := fun e => ne (inj p ub (bot p).isLt (e.trans z.symm))
    rw [h.last ub]; unfold up; split <;> omega
  by_cases e : top p < bot p
  · rw [SkewSlots.lostOne p e,← slot_J p,← h.truncated]
    congr 1
    ext i
    rw [in_slots,in_slots]
    have gt : (top p).val < (bot p).val := e
    have lt := (bot p).isLt
    constructor
    · rintro ⟨a,b,s⟩
      have t : i ≤ (bot p).val := by
        by_contra! f
        have := s (bot p).val (n+1) gt f (by omega) (by omega)
        omega
      exact ⟨a,by omega,fun u v r w x y => s u v r w x (by omega)⟩
    · rintro ⟨a,b,s⟩
      have t : i ≤ (bot p).val := by
        by_contra! f
        have := s (bot p).val i gt f le_rfl b
        omega
      refine ⟨a,by omega,?_⟩
      intro u v r w x y
      by_cases small : v < n+1
      · exact s u v r w x small
      · rw [show v = n+1 by omega,h.fresh]
        exact pos u (by omega) (by omega)
  · rw [SkewSlots.keptAll p (le_of_not_gt e),slots_terminal q (top p).isLt,h.truncated,slot_J]
    intro u m ub
    rw [h.fresh]
    exact pos u ub (by rw [Fin.lt_def] at e; omega)
theorem extra_base (n j : ℕ) : pinCount (n+1+1) 1 0 j = inside n j := by
  symm
  unfold inside pinCount PinChain
  apply countIns le_rfl (by omega) _ _ (fun _ h => h.1.left.tip)
  intro p q h
  have pk := at_top p
  have peak : Peak q (top p).val := by
    refine ⟨by omega,?_⟩
    rw [h.last pk.1]
    have := pk.2
    unfold up; split <;> omega
  have rank : WithRank q j ↔ Nat.card (Allowed p) = j+1 := by
    rw [← h.legal_count]
    refine ⟨?_,fun e => ⟨_,peak,e⟩⟩
    rintro ⟨m,t,s⟩
    rwa [peak_unique t peak] at s
  have e : ∀ i, i < n+1+1 → (1 < atN q i ↔ atN p i ≠ 0) := by
    intro i hi
    rw [h.last hi]; unfold up; split <;> omega
  rw [oneMark le_rfl h.fresh,rank,show n+2-1=n+1 by omega,e _ (by omega),e _ (by omega),
    ← h.validEnd (Or.inl le_rfl)]
  unfold Free
  simp only [and_assoc,and_left_comm,and_comm]
end LastCode
end
noncomputable section
namespace LastCode
open PowerSeries SkewRecurrences
def entries (l : ℕ) := if l = 0 then ordinary else inside
lemma entry_small (l n j : ℕ) (h : n < j) : entries l n j = 0 := by
  unfold entries
  split
  · have e := ordinary_order n j h
    rw [CS,coeff_mk] at e
    exact_mod_cast e
  · obtain ⟨U,r,_⟩ := tail_ratio
    have t := ratio_order ordinary_order U n j h
    rw [← r,DS,coeff_mk] at t
    exact_mod_cast t
def shifted (l k c j : ℕ) :=
  ∑ t ∈ Finset.range (k+1), mult c t * entries l k (j+t)
theorem shifted_step (l k c j : ℕ) :
    shifted l k (c+1) j = shifted l k c j + shifted l k (c+1) (j+1) := by
  unfold shifted
  rw [Finset.sum_range_succ',Finset.sum_range_succ' (fun t => mult c t * entries l k (j+t)),
    Finset.sum_range_succ (fun t => mult (c+1) t * entries l k (j+1+t))]
  have z : mult (c+1) 0 = mult c 0 := by cases c <;> simp [mult]
  rw [entry_small l k _ (show k < j+1+k by omega),mul_zero,add_zero,add_zero,z,add_right_comm _ _ (∑ t ∈ Finset.range k, _),
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mult_pascal,add_mul,show j+1+t = j+(t+1) by omega]
lemma shifted_zero {l k c j : ℕ} (h : k < j) : shifted l k c j = 0 := by
  apply Finset.sum_eq_zero
  intro t _
  rw [entry_small l k _ (show k < j+t by omega),mul_zero]
theorem pin_formula (l k c j : ℕ) (lo : l ≤ 1) :
    pinCount (k+1+l) l c j = shifted l k c j := by
  induction c generalizing j with
  | zero =>
    have a : pinCount (k+1+l) l 0 j = entries l k j := by
      rcases show l = 0 ∨ l = 1 by omega with rfl|rfl
      · exact pin_base k j
      · exact extra_base k j
    rw [a]
    simp [shifted,mult]
  | succ c ih =>
    suffices aux : ∀ n r : ℕ, k+1+l+(c+1) < r+n →
        pinCount (k+1+l) l (c+1) r = shifted l k (c+1) r from
      aux (k+1+l+c+2) j (by omega)
    intro n
    induction n with
    | zero =>
      intro r h
      exact (pin_none (by omega)).trans (shifted_zero (by omega)).symm
    | succ n recu =>
      intro r h
      rw [pin_step (show l < k+1+l by omega),shifted_step,ih,recu (r+1) (by omega)]
def packed (b l c : ℕ) := Nat.card {p : P (b+1) // Pinned p (b+1-c) l}
lemma pack_one (b l : ℕ) : packed b l 0 = packed b l 1 := by
  unfold packed
  rw [Nat.sub_zero,Nat.add_sub_cancel]
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight fun p => ?_
  have unique : ∀ u v, u < v → v < b+1 → b ≤ atN p u → b ≤ atN p v → False := by
    intro u v uv vb hu hv
    have := bound p vb
    have := bound p (show u < b+1 by omega)
    have := inj p (show u < b+1 by omega) vb (by omega)
    omega
  have make : ∀ B, b ≤ B → ∀ t, Pinned p t l → Pinned p B l := by
    intro B h t g
    refine ⟨g.left,g.good,?_,?_,g.firstHigh,g.lastHigh⟩
    · intro u v uv vb hu hv
      exact (unique u v uv vb (by omega) (by omega)).elim
    · intro u v w z uv vw wz zb hu _ hw _
      exact (unique u w (by omega) (by omega) (by omega) (by omega)).elim
  exact ⟨make b le_rfl _,make (b+1) (by omega) _⟩
theorem pack_positive (B l c : ℕ) (lo : l < B) :
    packed (B+c) l (c+1) = pinCount B l (c+1) 0 := by
  unfold packed pinCount
  rw [show B+c+1-(c+1) = B by omega,← Nat.add_assoc B c 1,
    ← pinstep_card lo (Nat.le_add_right B c)]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun p => ⟨fun g => ?_,fun h => h.1⟩)
  obtain ⟨m,h⟩ := peak_exists p
  refine ⟨g,m,h,?_⟩
  have a := peak_ne_end g.left (by omega) h
  have s : (slots p (m+1) (B+c+1)).card ≠ 0 :=
    fun e => by have := (slot_zero h.1).mp e; omega
  omega
theorem packed_formula (l n c : ℕ) (lo : l ≤ 1) :
    packed (n+1+l+(c-1)) l c =
      ∑ j ∈ Finset.range (n+1), mult (c-1+1) j * entries l n j := by
  cases c with
  | zero =>
    rw [pack_one,pack_positive (n+1+l) l 0 (by omega),pin_formula _ _ _ _ lo]
    simp [shifted]
  | succ c =>
    rw [Nat.add_sub_cancel,pack_positive _ _ _ (by omega),pin_formula _ _ _ _ lo]
    simp [shifted]
end LastCode
end
namespace LastCode
open SkewGluing
variable {b s t k B d l j : ℕ} {x x' : P (d+1)} {y : P (t+1)} {z : P (b+1)}
theorem finishAll (f : ℕ → ℕ) (sd : s ≤ d+1)
    (bd : ∀ i, i < s → f i ≤ d)
    (injf : ∀ i j, i < s → j < s → f i = f j → i = j) :
    ∃ x : P (d+1), SortedEnd x s ∧ ∀ i, i < s → atN x i = f i := by
  let U := (Finset.range s).image f
  let V := Finset.range (d+1) \ U
  have sub : U ⊆ Finset.range (d+1) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (bd j (Finset.mem_range.mp hj)))
  have cu : U.card = s := by
    refine (Finset.card_image_iff.mpr ?_).trans (Finset.card_range _)
    exact fun i hi j hj e => injf _ _ (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) e
  have cv : V.card = d+1-s := by
    unfold V
    rw [Finset.card_sdiff_of_subset sub,Finset.card_range,cu]
  let e := V.orderEmbOfFin cv
  let g := fun i : ℕ => if h : s ≤ i ∧ i ≤ d then e ⟨i-s,by omega⟩ else f i
  have back : ∀ i, s ≤ i → i ≤ d → g i ∈ V := by
    intro i si ib
    unfold g; rw [dif_pos ⟨si,ib⟩]; exact V.orderEmbOfFin_mem cv _
  have ord : ∀ i j, s ≤ i → i < j → j ≤ d → g i < g j := by
    intro i j si ij jd
    unfold g
    rw [dif_pos (show s ≤ i ∧ i ≤ d by omega),dif_pos (show s ≤ j ∧ j ≤ d by omega)]
    apply e.strictMono
    simp only [Fin.lt_def]; omega
  have front : ∀ i, i < s → g i = f i := fun i hi => dif_neg (by omega)
  have hb : ∀ i, i < d+1 → g i < d+1 := by
    intro i hi
    rcases lt_or_ge i s with h|h
    · rw [front i h]; exact Nat.lt_succ_of_le (bd _ h)
    exact Finset.mem_range.mp (Finset.mem_sdiff.mp (back i h (by omega))).1
  have neq : ∀ i j, i < j → j < d+1 → g i ≠ g j := by
    intro i j ij jb eq
    by_cases si : s ≤ i
    · exact (ord i j si ij (by omega)).ne eq
    rw [front i (by omega)] at eq
    by_cases sj : s ≤ j
    · exact (Finset.mem_sdiff.mp (back j sj (by omega))).2
        (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),eq⟩)
    rw [front j (by omega)] at eq
    exact ij.ne (injf i j (by omega) (by omega) eq)
  obtain ⟨y,hy⟩ := realize g hb (by
    intro i j hi hj eq
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (neq i j h hj eq)
    · exact h
    · exact False.elim (neq j i h hi eq.symm))
  refine ⟨y,?_,fun i hi => (hy i (by omega)).trans (front i hi)⟩
  intro i j si ij jd
  rw [hy i (by omega),hy j (by omega)]
  exact ord _ _ si ij jd
structure Dim (b d t s B k : ℕ) : Prop where
  size : b = B+d
  split : b = s+1+t
  small : s ≤ d
  ks : k < s
  pos : 0 < B
structure Head (x : P (d+1)) (s k : ℕ) : Prop where
  endval : atN x s = k
  anchor : ∃ i, i < s ∧ atN x i = k+1
  large : ∀ i, s < i → i ≤ d → k+1 < atN x i
  sorted : SortedEnd x (s+1)
structure Front (z : P (b+1)) (s k B : ℕ) : Prop where
  endval : atN z s = k
  anchor : ∃ i, i < s ∧ atN z i = k+1+B
  band : ∀ i, i ≤ s → atN z i ≤ k ∨ k+1+B ≤ atN z i
  allLow : ∀ i, i ≤ b → atN z i ≤ k → i ≤ s
def push (k B v : ℕ) := if v ≤ k then v else v+B
lemma push_strict (k B : ℕ) : StrictMono (push k B) := by
  intro u v h; unfold push; split <;> split <;> omega
def spread (x : P (d+1)) (s k B v : ℕ) :=
  if v < B then k+1+v else atN x (s+1+(v-B))+B
structure Link (z : P (b+1)) (x : P (d+1)) (y : P (t+1)) (s k B : ℕ) : Prop where
  dim : Dim b d t s B k
  hd : Head x s k
  pre : ∀ i, i ≤ s → atN z i = push k B (atN x i)
  post : ∀ i, i ≤ t → atN z (s+1+i) = spread x s k B (atN y i)
lemma Dim.idx (a : Dim b d t s B k) {v : ℕ} (bv : B ≤ v) (vt : v ≤ t) :
    s+1+(v-B) ≤ d := by have := a.size; have := a.split; omega
lemma Dim.high (a : Dim b d t s B k) (h : Head x s k) {v : ℕ} (bv : B ≤ v) (vt : v ≤ t) :
    k+1+B < spread x s k B v := by
  have := h.large _ (by omega) (a.idx bv vt)
  rw [spread,if_neg (by omega)]; omega
lemma Dim.mon (a : Dim b d t s B k) (h : Head x s k) {u v : ℕ} (uv : u < v) (vt : v ≤ t) :
    spread x s k B u < spread x s k B v := by
  by_cases bv : v < B
  · simp only [spread,if_pos bv,if_pos (show u < B by omega)]; omega
  by_cases bu : u < B
  · have := a.high h (not_lt.mp bv) vt
    rw [show spread x s k B u = k+1+u from if_pos bu]; omega
  have := h.sorted (s+1+(u-B)) (s+1+(v-B)) (by omega) (by omega) (a.idx (not_lt.mp bv) vt)
  simp only [spread,if_neg bu,if_neg bv]; omega
lemma Dim.unique (a : Dim b d t s B k) (h : Head x s k) {u v : ℕ} (ut : u ≤ t) (vt : v ≤ t)
    (e : spread x s k B u = spread x s k B v) : u = v := by
  rcases lt_trichotomy u v with lt|lt|lt
  · exact False.elim ((a.mon h lt vt).ne e)
  · exact lt
  · exact False.elim ((a.mon h lt ut).ne e.symm)
lemma Dim.disjoint (a : Dim b d t s B k) (h : Head x s k) {i v : ℕ} (is' : i ≤ s)
    (vt : v ≤ t) : push k B (atN x i) ≠ spread x s k B v := by
  have := a.small
  by_cases lt : v < B
  · rw [spread,if_pos lt]; unfold push; split <;> omega
  have hd := a.idx (not_lt.mp lt) vt
  have big := h.large _ (by omega) hd
  have ne : atN x i ≠ atN x (s+1+(v-B)) :=
    fun e => by have := inj x (show i < d+1 by omega) (by omega) e; omega
  rw [spread,if_neg lt]; unfold push; split <;> omega
theorem link_make (a : Dim b d t s B k) (h : Head x s k) (y : P (t+1)) :
    ∃ z : P (b+1), Link z x y s k B := by
  have := a.size
  have := a.small
  have := a.split
  let g := fun i => if i ≤ s then push k B (atN x i) else spread x s k B (atN y (i-(s+1)))
  have bd : ∀ i, i < b+1 → g i < b+1 := by
    intro i ib
    unfold g; split
    · have := bound x (show i < d+1 by omega)
      unfold push; split <;> omega
    · have := bound y (show i-(s+1)<t+1 by omega)
      unfold spread; split
      · have := a.ks; omega
      · rename_i e
        have := bound x (Nat.lt_succ_of_le (a.idx (not_lt.mp e) (by omega))); omega
  obtain ⟨p,hp⟩ := realize g bd (by
    intro i j ib jb e
    have v : ∀ u, s < u → u ≤ b → atN y (u-(s+1)) ≤ t :=
      fun u _ _ => Nat.le_of_lt_succ (bound y (by omega))
    unfold g at e
    split at e <;> split at e
    · exact inj x (by omega) (by omega) ((push_strict k B).injective e)
    · exact False.elim (a.disjoint h (by omega) (v j (by omega) (by omega)) e)
    · exact False.elim (a.disjoint h (by omega) (v i (by omega) (by omega)) e.symm)
    · have := inj y (by omega) (by omega) (a.unique h (v i (by omega) (by omega))
        (v j (by omega) (by omega)) e)
      omega)
  refine ⟨p,a,h,fun i hi => (hp i (by omega)).trans (if_pos hi),?_⟩
  intro i hi
  rw [hp _ (by omega)]
  simp only [g,if_neg (show ¬s+1+i ≤ s by omega),Nat.add_sub_cancel_left]
theorem link_read (a : Dim b d t s B k) (r : Front z s k B) :
    ∃ (x : P (d+1)) (y : P (t+1)), Link z x y s k B := by
  have := a.size
  have := a.split
  have := a.small
  let f := fun i => if atN z i ≤ k then atN z i else atN z i - B
  have pre : ∀ i, i ≤ s → atN z i = push k B (f i) := by
    intro i hi
    have := r.band i hi
    unfold push f; split_ifs <;> omega
  obtain ⟨x,sort,px⟩ := finishAll (d:=d) (s:=s+1) f (by omega) (by
    intro i hi
    have := bound z (show i < b+1 by omega)
    have := a.ks
    unfold f; split <;> omega) (by
    intro i j hi hj eq
    exact inj z (by omega) (by omega) (by rw [pre i (by omega),pre j (by omega),eq]))
  have pr : ∀ i, i ≤ s → atN z i = push k B (atN x i) := by
    intro i hi; rw [px i (by omega)]; exact pre i hi
  obtain ⟨u,us,hu⟩ := r.anchor
  have anchor : atN x u = k+1 := (push_strict k B).injective
    ((pr u us.le).symm.trans (hu.trans (if_neg (by omega) : push k B (k+1) = _).symm))
  have hd : Head x s k := by
    refine ⟨by rw [px s (by omega)]; simp [f,r.endval],⟨u,us,anchor⟩,?_,sort⟩
    intro i si id
    by_contra! e
    by_cases h : atN x i = k+1
    · have := inj x (show i<d+1 by omega) (show u<d+1 by omega) (h.trans anchor.symm); omega
    have := a.ks
    obtain ⟨j,jb,eq⟩ := onto z (show atN x i < b+1 by omega)
    have js := r.allLow j (by omega) (by omega)
    have ne := inj x (show i<d+1 by omega) (show j<d+1 by omega)
      (by rw [px j (by omega)]; unfold f; rw [eq,if_pos (by omega)])
    omega
  have find : ∀ i, i < t+1 → ∃ v, v ≤ t ∧ spread x s k B v = atN z (s+1+i) := by
    intro i hi
    let w := atN z (s+1+i)
    have wb : w ≤ b := Nat.le_of_lt_succ (bound z (by omega))
    have wk : k < w := by
      by_contra! e; have := r.allLow _ (by omega) e; omega
    by_cases lt : w < k+1+B
    · refine ⟨w-(k+1),by omega,?_⟩
      rw [spread,if_pos (by omega)]; change _ = w; omega
    obtain ⟨j,jd,eq⟩ := onto x (show w-B < d+1 by omega)
    have sj : s < j := by
      by_contra! js
      have e := pr j js
      rw [eq,push,if_neg (by omega)] at e
      have := inj z (show j < b+1 by omega) (show s+1+i < b+1 by omega)
        (show atN z j = w by omega)
      omega
    refine ⟨B+(j-(s+1)),by omega,?_⟩
    rw [spread,if_neg (by omega),Nat.add_sub_cancel_left,Nat.add_sub_of_le sj,eq]
    change _ = w; omega
  let g := fun i => if hi : i < t+1 then (find i hi).choose else 0
  have spec : ∀ i, i < t+1 → g i ≤ t ∧ spread x s k B (g i) = atN z (s+1+i) := by
    intro i hi; simp only [g,dif_pos hi]; exact (find i hi).choose_spec
  obtain ⟨y,hy⟩ := realize g (n:=t+1) (fun i hi => Nat.lt_succ_of_le (spec i hi).1) (by
    intro i j hi hj e
    have := inj z (show s+1+i<b+1 by omega) (show s+1+j<b+1 by omega)
      (by rw [← (spec i hi).2,← (spec j hj).2,e])
    omega)
  refine ⟨x,y,a,hd,pr,?_⟩
  intro i hi; rw [hy i (by omega),(spec i (by omega)).2]
end LastCode
namespace LastCode
open SkewGluing
variable {b s t k B d l : ℕ} {x : P (d+1)} {y : P (t+1)} {z : P (b+1)}
lemma Link.front (w : Link z x y s k B) : Front z s k B := by
  obtain ⟨a,h,e⟩ := w.hd.anchor
  have := w.dim.split
  refine ⟨by rw [w.pre s le_rfl,w.hd.endval]; simp [push],
    ⟨a,h,by rw [w.pre _ h.le,e,push,if_neg (by omega)]⟩,?_,?_⟩
  · intro i hi; rw [w.pre i hi,push]; split <;> omega
  intro i ib low
  by_contra! gt
  obtain ⟨u,ut,rfl⟩ : ∃ u, u ≤ t ∧ i = s+1+u := ⟨i-(s+1),by omega,by omega⟩
  rw [w.post u ut] at low
  by_cases g : atN y u < B
  · rw [spread,if_pos g] at low; omega
  have := w.dim.high w.hd (not_lt.mp g) (Nat.le_of_lt_succ (bound y (by omega)))
  omega
lemma Link.factors (w : Link z x y s k B) {x' : P (d+1)} {y' : P (t+1)}
    (w' : Link z x' y' s k B) : x = x' ∧ y = y' := by
  have eq : x = x' := by
    apply prefix_unique w.hd.sorted w'.hd.sorted
    intro i hi
    exact (push_strict k B).injective ((w.pre i (by omega)).symm.trans (w'.pre i (by omega)))
  subst x'
  refine ⟨rfl,extP ?_⟩
  intro i hi
  exact w.dim.unique w.hd (Nat.le_of_lt_succ (bound y hi)) (Nat.le_of_lt_succ (bound y' hi))
    ((w.post i (by omega)).symm.trans (w'.post i (by omega)))
lemma Link.unique (w : Link z x y s k B) {z' : P (b+1)} (w' : Link z' x y s k B) : z = z' := by
  have := w.dim.split
  apply extP
  intro i ib
  by_cases a : i ≤ s
  · rw [w.pre i a,w'.pre i a]
  obtain ⟨r,h,rfl⟩ : ∃ r, r ≤ t ∧ i = s+1+r := ⟨i-(s+1),by omega,by omega⟩
  rw [w.post r h,w'.post r h]
lemma Link.rel (w : Link z x y s k B) {i j : ℕ} (it : i ≤ t) (jt : j ≤ t) :
    atN z (s+1+i) < atN z (s+1+j) ↔ atN y i < atN y j := by
  rw [w.post i it,w.post j jt]
  have u := Nat.le_of_lt_succ (bound y (Nat.lt_succ_of_le it))
  have v := Nat.le_of_lt_succ (bound y (Nat.lt_succ_of_le jt))
  refine ⟨fun lt => ?_, fun a => w.dim.mon w.hd a v⟩
  rcases lt_trichotomy (atN y i) (atN y j) with h|h|h
  · exact h
  · rw [h] at lt; exact False.elim (lt_irrefl _ lt)
  · exact False.elim (lt_asymm lt (w.dim.mon w.hd h u))
lemma Link.mark (w : Link z x y s k B) {i : ℕ} (it : i ≤ t) :
    k+1+B < atN z (s+1+i) ↔ B ≤ atN y i := by
  rw [w.post i it]
  by_cases h : B ≤ atN y i
  · exact iff_of_true (w.dim.high w.hd h (Nat.le_of_lt_succ (bound y (by omega)))) h
  rw [spread,if_pos (by omega)]; omega
lemma Link.tail_tests (w : Link z x y s k B) (S : Fin (b+1)) (hs : S.val = s) :
    (Clean (values z) (Tail S) ↔ Valid y) ∧
    (Rising (values z) (Tail S) (k+1+B) ↔ Asc y B) ∧
    (Separated (values z) (Tail S) (k+1+B) ↔ Gaps y B) := by
  have split := w.dim.split
  let f : Fin (t+1) → Fin (b+1) := fun i => ⟨s+1+i.val,by omega⟩
  have mono : StrictMono f := by
    intro i j h
    simp only [f,Fin.lt_def]; omega
  have mem : ∀ i, Tail S i ↔ ∃ j, f j = i := by
    intro i
    unfold Tail
    constructor
    · intro si
      exact ⟨⟨i.val-(s+1),by omega⟩,Fin.ext (show s+1+(i.val-(s+1)) = i.val by omega)⟩
    · rintro ⟨j,rfl⟩; simp only [f,Fin.lt_def]; omega
  have rel : ∀ i j, values z (f i) < values z (f j) ↔ atN y i.val < atN y j.val := by
    intro i j
    unfold values
    rw [← readFin z,← readFin z]
    exact w.rel (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
  have mark : ∀ i, k+1+B < values z (f i) ↔ B ≤ atN y i.val := by
    intro i
    unfold values
    rw [← readFin z]; exact w.mark (Nat.le_of_lt_succ i.isLt)
  have low : ∀ i, values z (f i) ≤ k+1+B ↔ atN y i.val < B := by
    intro i; rw [← not_lt,mark,not_le]
  have sel : Selection z (Tail S) y (OrderEmbedding.ofStrictMono f mono) := by
    refine ⟨mem,fun i j => ?_⟩
    have := rel i j
    rw [readFin,readFin] at this
    exact this.symm
  refine ⟨sel.clean.symm,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro a i j ij jt hi hj
    let u : Fin (t+1) := ⟨i,by omega⟩
    let v : Fin (t+1) := ⟨j,jt⟩
    exact (rel u v).mp (a _ _ ((mem _).mpr ⟨u,rfl⟩) ((mem _).mpr ⟨v,rfl⟩)
      (mono (show u < v from ij)) ((mark u).mpr hi) ((mark v).mpr hj))
  · intro a i j ti tj ij hi hj
    obtain ⟨u,rfl⟩ := (mem i).mp ti
    obtain ⟨v,rfl⟩ := (mem j).mp tj
    exact (rel u v).mpr (a _ _ (mono.lt_iff_lt.mp ij) v.isLt
      ((mark u).mp hi) ((mark v).mp hj))
  · intro a i j k r ij jk kr rt hi hj hk hr
    let I : Fin (t+1) := ⟨i,by omega⟩
    let J : Fin (t+1) := ⟨j,by omega⟩
    let K : Fin (t+1) := ⟨k,by omega⟩
    let R : Fin (t+1) := ⟨r,rt⟩
    exact (rel R J).mp (a _ _ _ _ ((mem _).mpr ⟨I,rfl⟩) ((mem _).mpr ⟨J,rfl⟩)
      ((mem _).mpr ⟨K,rfl⟩) ((mem _).mpr ⟨R,rfl⟩) (mono (show I < J from ij))
      (mono (show J < K from jk)) (mono (show K < R from kr))
      ((mark I).mpr hi) ((low J).mpr hj) ((mark K).mpr hk) ((low R).mpr hr))
  · intro a i j k r ti tj tk tr ij jk kr hi hj hk hr
    obtain ⟨I,rfl⟩ := (mem i).mp ti
    obtain ⟨J,rfl⟩ := (mem j).mp tj
    obtain ⟨K,rfl⟩ := (mem k).mp tk
    obtain ⟨R,rfl⟩ := (mem r).mp tr
    exact (rel R J).mpr (a _ _ _ _ (mono.lt_iff_lt.mp ij) (mono.lt_iff_lt.mp jk)
      (mono.lt_iff_lt.mp kr) R.isLt ((mark I).mp hi) ((low J).mp hj)
      ((mark K).mp hk) ((low R).mp hr))
end LastCode
namespace LastCode
open SkewGluing
variable {b s t k B d l : ℕ} {x : P (d+1)} {y : P (t+1)} {z : P (b+1)}
def liftCore (k B l v : ℕ) := if v ≤ k then v else if v = k+1 then k+1+l else v+(B-1)
lemma lift_mono (lo : l < B) (k : ℕ) : StrictMono (liftCore k B l) := by
  intro u v uv
  unfold liftCore; split_ifs <;> omega
lemma lift_up (lo : l < B) (k v : ℕ) : liftCore k B l (up (k+1) v) = push k B v := by
  unfold liftCore up push; split_ifs <;> omega
def GoodCore (x : P (d+1)) (k : ℕ) := ∃ q, Ins (d+1) (k+1) x q ∧ Valid q
set_option maxHeartbeats 1200000 in
lemma Link.skel (w : Link z x y s k B) (lo : l < B) (tip : atN z b = k+1+l)
    {H S : Fin (b+1)} (anchor : values z H = k+1+B) (sp : S.val = s)
    (rise : Rising (values z) (Tail S) (k+1+B)) :
    Clean (values z) (Skeleton (values z) H S (Fin.last b)) ↔ GoodCore x k := by
  obtain ⟨sz,spl,sd,ks,_⟩ := w.dim
  obtain ⟨q,a⟩ := makeIns le_rfl (show k+1 ≤ d+1 by omega) x
  have bd : ∀ i : Fin (d+1+1), liftCore k B l (q i).val < b+1 := by
    intro i; unfold liftCore; split_ifs <;> omega
  let f : Fin (d+1+1) → Fin (b+1) := fun i => z.symm ⟨_,bd i⟩
  have val : ∀ i, values z (f i) = liftCore k B l (q i).val := by
    intro i; simp [f,values]
  have old : ∀ i : Fin (d+1+1), i.val ≤ d → values z (f i) = push k B (atN x i.val) := by
    intro i h
    rw [val,← readFin,a.last (by omega),lift_up lo]
  have last : ∀ i : Fin (d+1+1), i.val = d+1 → (f i).val = b := by
    intro i h
    have e := val i
    unfold values at e
    rw [← readFin z,← readFin q,h,a.fresh,liftCore,if_neg (by omega),if_pos rfl] at e
    exact inj z (f i).isLt (by omega) (e.trans tip.symm)
  have pre : ∀ i : Fin (d+1+1), i.val ≤ s → (f i).val = i.val := by
    intro i h
    have e := old i (by omega)
    unfold values at e; rw [← readFin] at e
    exact inj z (f i).isLt (by omega) (e.trans (w.pre _ h).symm)
  have big : ∀ i : Fin (d+1+1), s < i.val → i.val ≤ d → k+1+B < values z (f i) := by
    intro i h e
    have := w.hd.large i.val h e
    rw [old i e,push,if_neg (by omega)]; omega
  have past : ∀ i : Fin (d+1+1), s < i.val → i.val ≤ d → Tail S (f i) := by
    intro i h e
    unfold Tail
    by_contra! g
    have u := old i e; unfold values at u
    rw [← readFin,w.pre _ (by omega)] at u
    have := inj x (show (f i).val < d+1 by omega) (by omega) ((push_strict k B).injective u)
    omega
  have mono : StrictMono f := by
    intro i j ij
    have ne : f i ≠ f j := by
      intro e
      have r := val i; rw [e,val] at r
      exact ij.ne (q.injective (Fin.ext ((lift_mono lo k).injective r.symm)))
    by_cases e : j.val = d+1
    · have := last j e; omega
    have jd : j.val ≤ d := by omega
    by_cases u : j.val ≤ s
    · have := pre i (by omega); have := pre j u; omega
    have tj := past j (by omega) jd
    by_cases h : i.val ≤ s
    · have := pre i h; unfold Tail at tj; omega
    have ti := past i (by omega) (by omega)
    by_contra! bad
    have r := rise _ _ tj ti (lt_of_le_of_ne bad (Ne.symm ne))
      (big j (by omega) jd) (big i (by omega) (by omega))
    rw [old _ jd,old _ (by omega)] at r
    exact (not_lt.mpr (w.hd.sorted _ _ (by omega) ij jd).le) ((push_strict k B).lt_iff_lt.mp r)
  have sel : Selection z (Skeleton (values z) H S (Fin.last b)) q (OrderEmbedding.ofStrictMono f mono) := by
    constructor
    · intro i
      change Skeleton (values z) H S (Fin.last b) i ↔ ∃ j, f j = i
      constructor
      · rintro (h|h|h)
        · let j : Fin (d+1+1) := ⟨i.val,by omega⟩
          exact ⟨j,Fin.ext (pre j (show i.val ≤ s by omega))⟩
        · rw [anchor] at h
          unfold values at h
          let r : Fin (d+1+1) := ⟨(z i).val-(B-1),by omega⟩
          refine ⟨q.symm r,z.injective (Fin.ext ?_)⟩
          change values z (f (q.symm r)) = (z i).val
          rw [val,Equiv.apply_symm_apply]
          simp only [liftCore,r]; split_ifs <;> omega
        · exact ⟨Fin.last _,Fin.ext (by rw [last _ rfl,h]; rfl)⟩
      · rintro ⟨i,rfl⟩
        by_cases h : i.val ≤ s
        · exact Or.inl (by have := pre i h; omega)
        by_cases e : i.val ≤ d
        · exact Or.inr (Or.inl (by rw [anchor]; exact big _ (by omega) e))
        exact Or.inr (Or.inr (Fin.ext (last i (by omega))))
    · intro i j
      change (q i).val < (q j).val ↔ values z (f i) < values z (f j)
      rw [val,val,(lift_mono lo k).lt_iff_lt]
  rw [← sel.clean]
  exact ⟨fun h => ⟨q,a,h⟩,fun ⟨r,u,v⟩ => by rw [a.unique u]; exact v⟩
end LastCode
namespace LastCode
open SkewGluing
variable {b s t k B d l w : ℕ} {x : P (d+1)} {y : P (t+1)} {z : P (b+1)}
def Run (z : P (b+1)) (w : ℕ) := ∀ i j, i < j → j < w → atN z i < atN z j
structure Shape (z : P (b+1)) (L w : ℕ) : Prop where
  tip : atN z b = L
  ord : LowInc z b L
  gap : ∀ i, i < b → atN z i < L → L ≤ atN z (i+1)
  fst : L < atN z 0
  lst : L < atN z (b-1)
  len : w ≤ b+1
  run : Run z w
structure Start (x : P (d+1)) (s k w : ℕ) : Prop where
  ord : LowInc x (s+1) k
  gap : ∀ i, i < s → atN x i < k → k < atN x (i+1)
  fst : k < atN x 0
  len : w ≤ s
  run : Run x w
structure Ends (y : P (t+1)) (l : ℕ) : Prop where
  tip : atN y t = l
  fst : l < atN y 0
  lst : l < atN y (t-1)
lemma Link.pre_low (a : Link z x y s k B) (lo : l < B) {i : ℕ} (hi : i ≤ s) :
    (atN z i < k+1+l ↔ atN x i ≤ k) ∧ (k+1+l < atN z i ↔ k < atN x i) := by
  rw [a.pre _ hi,push]; split <;> omega
lemma Link.pre_rel (a : Link z x y s k B) {i j : ℕ} (hi : i ≤ s) (hj : j ≤ s) :
    atN z i < atN z j ↔ atN x i < atN x j := by
  rw [a.pre i hi,a.pre j hj,(push_strict k B).lt_iff_lt]
lemma Link.post_low (a : Link z x y s k B) (lo : l < B) {i : ℕ} (hi : i ≤ t) :
    (atN z (s+1+i) = k+1+l ↔ atN y i = l) ∧ (k+1+l < atN z (s+1+i) ↔ l < atN y i) := by
  rw [a.post _ hi]
  by_cases lt : atN y i < B
  · rw [spread,if_pos lt]; omega
  have := a.dim.high a.hd (not_lt.mp lt) (Nat.le_of_lt_succ (bound y (by omega)))
  omega
lemma Link.order (a : Link z x y s k B) (lo : l < B) (small : l ≤ 1)
    (tip : atN z b = k+1+l) (ord : LowInc x (s+1) k) : LowInc z b (k+1+l) := by
  have := a.dim.split
  intro i j ij jb il jl
  have ne : ∀ u, u < b → atN z u ≠ k+1+l := fun u ub e =>
    ub.ne (inj z (by omega) (by omega) (e.trans tip.symm))
  by_cases pre : j ≤ s
  · exact (a.pre_rel (by omega) pre).mpr (ord i j ij (by omega)
      ((a.pre_low lo (by omega)).1.mp (lt_of_le_of_ne il (ne i (by omega))))
      ((a.pre_low lo pre).1.mp (lt_of_le_of_ne jl (ne j jb))))
  have high : ∀ u, u ≤ b → s < u → k < atN z u :=
    fun u ub su => lt_of_not_ge fun e => su.not_ge (a.front.allLow u ub e)
  have := high j jb.le (by omega)
  by_cases u : i ≤ s
  · have := a.front.band i u; omega
  have := high i (by omega) (by omega)
  have := ne i (by omega)
  have := ne j jb
  have neq : atN z i ≠ atN z j := fun e => ij.ne (inj z (by omega) (by omega) e)
  omega
lemma Link.shape (a : Link z x y s k B) (lo : l < B) (small : l ≤ 1) (tp : 0 < t) :
    Shape z (k+1+l) w ↔ Start x s k w ∧ Ends y l := by
  obtain ⟨_,spl,_,ks,_⟩ := a.dim
  have fst := (a.post_low lo (Nat.zero_le t)).2
  rw [Nat.add_zero] at fst
  have lst := (a.post_low lo (Nat.sub_le t 1)).2
  rw [show s+1+(t-1)=b-1 by omega] at lst
  have tip := (a.post_low lo (le_refl t)).1
  rw [← spl] at tip
  constructor
  · intro h
    have gap : ∀ i, i < s → atN x i < k → k < atN x (i+1) := by
      intro i is' low
      have r := h.gap i (by omega) ((a.pre_low lo is'.le).1.mpr low.le)
      have := (a.pre_low lo (show i+1 ≤ s by omega)).1
      omega
    have prv : k < atN x (s-1) := by
      by_contra! le
      have ne : atN x (s-1) ≠ k := fun e =>
        (show s-1 ≠ s by omega) (inj x (by have := a.dim.small; omega)
          (by have := a.dim.small; omega) (e.trans a.hd.endval.symm))
      have := gap (s-1) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega),a.hd.endval] at this
      omega
    have len : w ≤ s := by
      by_contra! lt
      have e := (a.pre_rel (Nat.sub_le s 1) le_rfl).mp (h.run (s-1) s (by omega) lt)
      rw [a.hd.endval] at e; omega
    refine ⟨⟨?_,gap,(a.pre_low lo (Nat.zero_le _)).2.mp h.fst,len,?_⟩,
      ⟨tip.mp h.tip,fst.mp (h.gap s (by omega) (by rw [a.front.endval]; omega) |>.lt_of_ne
        (fun eq => (show s+1 ≠ b by omega) (inj z (by omega) (by omega) (eq.symm.trans h.tip.symm)))),
        lst.mp h.lst⟩⟩
    · intro i j ij jb u v
      exact (a.pre_rel (by omega) (by omega)).mp (h.ord _ _ ij (by omega)
        ((a.pre_low lo (by omega)).1.mpr u).le ((a.pre_low lo (by omega)).1.mpr v).le)
    · intro i j ij jb; exact (a.pre_rel (by omega) (by omega)).mp (h.run i j ij jb)
  · rintro ⟨h,g⟩
    have tt := tip.mpr g.tip
    have len := h.len
    have o := a.order lo small tt h.ord
    refine ⟨tt,o,?_,(a.pre_low lo (Nat.zero_le _)).2.mpr h.fst,lst.mpr g.lst,by omega,?_⟩
    · intro i ib low
      rcases lt_trichotomy i s with lt|eq|gt
      · have e := (a.pre_low lo lt.le).1.mp low
        have ne : atN x i ≠ k := fun e => lt.ne (inj x (by have := a.dim.small; omega)
          (by have := a.dim.small; omega) (e.trans a.hd.endval.symm))
        exact ((a.pre_low lo (by omega)).2.mpr (h.gap i lt (by omega))).le
      · subst i; exact (fst.mpr g.fst).le
      have big : k < atN z i := lt_of_not_ge fun e => gt.not_ge (a.front.allLow i ib.le e)
      by_contra! bad
      by_cases e : i+1 = b
      · rw [e,tt] at bad; omega
      have := o i (i+1) (by omega) (by omega) low.le bad.le
      omega
    · intro i j ij jb; exact (a.pre_rel (by omega) (by omega)).mpr (h.run i j ij jb)
end LastCode
namespace LastCode
open SkewGluing
variable {b s t k B d l w : ℕ} {x : P (d+1)} {y : P (t+1)} {z : P (b+1)}
def SepObj (z : P (b+1)) (L w : ℕ) := Valid z ∧ Shape z L w
def PrefixObj (x : P (d+1)) (s k w : ℕ) := Head x s k ∧ Start x s k w ∧ GoodCore x k
lemma Link.good (a : Link z x y s k B) (lo : l < B) (g : Shape z (k+1+l) w) :
    Valid z ↔ GoodCore x k ∧ Asc y B ∧ Gaps y B ∧ Valid y := by
  obtain ⟨r,rs,h⟩ := a.front.anchor
  have := a.dim.split
  let H : Fin (b+1) := ⟨r,by omega⟩
  let S : Fin (b+1) := ⟨s,by omega⟩
  let Z : Fin (b+1) := Fin.last b
  have anchor : values z H = k+1+B := (readFin z H).symm.trans h
  have pivot : values z S = k := (readFin z S).symm.trans a.front.endval
  have tip : values z Z = k+1+l := (readFin z Z).symm.trans g.tip
  have f : Frame (values z) H S Z := by
    refine ⟨fun _ _ e => z.injective (Fin.ext e),fun i => Fin.le_last i,rs,
      show s < b by omega,by rw [pivot,tip]; omega,by rw [tip,anchor]; omega,?_,?_⟩
    · intro i is' gt
      rw [anchor]
      have e := a.front.band i.val is'
      rw [readFin] at e
      rw [tip] at gt; unfold values at *; omega
    · intro i j ij il jl
      rw [tip] at il jl
      unfold values at *
      rw [← readFin z i,← readFin z j] at *
      rcases (Fin.le_last j).lt_or_eq with jb|jb
      · exact g.ord _ _ ij jb il jl
      subst j
      rw [Fin.val_last,g.tip]
      exact lt_of_le_of_ne il (fun e => ij.ne (z.injective (Fin.ext
        ((readFin z i).symm.trans (e.trans tip.symm)))))
  obtain ⟨cl,ri,se⟩ := a.tail_tests S rfl
  rw [← anchor] at ri se
  rw [Valid,official,prefixCut f]
  constructor
  · rintro ⟨sk,sep,sm⟩
    have rise := f.rising sk
    exact ⟨(a.skel lo g.tip anchor rfl (by rw [← anchor]; exact rise)).mp sk,
      ri.mp rise,se.mp sep,cl.mp ((collapse rise sep).mpr sm)⟩
  · rintro ⟨co,inc,gap,v⟩
    have rise := ri.mpr inc
    exact ⟨(a.skel lo g.tip anchor rfl (by rw [← anchor]; exact rise)).mpr co,
      se.mpr gap,(collapse rise (se.mpr gap)).mp (cl.mpr v)⟩
lemma Link.both (a : Link z x y s k B) (lo : l < B) (small : l ≤ 1) (tp : 0 < t) :
    SepObj z (k+1+l) w ↔ PrefixObj x s k w ∧ Pinned y B l := by
  constructor
  · rintro ⟨v,h⟩
    obtain ⟨pr,g⟩ := (a.shape lo small tp).mp h
    obtain ⟨co,asc,gap,vy⟩ := (a.good lo h).mp v
    refine ⟨⟨a.hd,pr,co⟩,⟨⟨g.tip,?_⟩,vy,asc,gap,g.fst,g.lst⟩⟩
    intro i j ij jt il jl
    have n1 : atN y i ≠ l := fun e => (show i ≠ t by omega)
      (inj y (by omega) (by omega) (e.trans g.tip.symm))
    have n2 : atN y j ≠ l := fun e => jt.ne
      (inj y (by omega) (by omega) (e.trans g.tip.symm))
    have := inj y (show i < t+1 by omega) (show j < t+1 by omega)
      (by omega : atN y i = atN y j)
    omega
  · rintro ⟨⟨_,pr,co⟩,g⟩
    have h := (a.shape lo small tp).mpr ⟨pr,g.left.tip,g.firstHigh,g.lastHigh⟩
    exact ⟨(a.good lo h).mpr ⟨co,g.asc,g.gaps,g.good⟩,h⟩
noncomputable def coresE (d s k w : ℕ) := Nat.card {x : P (d+1) // PrefixObj x s k w}
theorem cut_product (a : Dim b d t s B k) (lo : l < B) (small : l ≤ 1) (tp : 0 < t) (w : ℕ) :
    Nat.card {z : P (b+1) // SepObj z (k+1+l) w ∧ Front z s k B} =
      coresE d s k w * Nat.card {y : P (t+1) // Pinned y B l} := by
  unfold coresE
  rw [← Nat.card_prod]
  apply cardRel (fun z xy => Link z.val xy.1.val xy.2.val s k B)
  · intro z
    obtain ⟨x,y,u⟩ := link_read a z.property.2
    obtain ⟨p,q⟩ := (u.both lo small tp).mp z.property.1
    exact ⟨(⟨x,p⟩,⟨y,q⟩),u⟩
  · rintro ⟨⟨x,g⟩,⟨y,h⟩⟩
    obtain ⟨z,u⟩ := link_make a g.1 y
    exact ⟨⟨z,(u.both lo small tp).mpr ⟨g,h⟩,u.front⟩,u⟩
  · exact fun _ _ _ u v => Subtype.ext (u.unique v)
  · intro z x y u v
    obtain ⟨p,q⟩ := u.factors v
    exact Prod.ext (Subtype.ext p) (Subtype.ext q)
end LastCode
namespace LastCode
variable {b n k l w D c s B : ℕ} {z : P (b+1)}
lemma Front.unique (r : Front z s k B) {s' B' : ℕ} (g : Front z s' k B')
    (sb : s < b) (sb' : s' < b) : s = s' ∧ B = B' := by
  have e := inj z (show s < b+1 by omega) (show s' < b+1 by omega)
    (r.endval.trans g.endval.symm)
  obtain ⟨i,is',u⟩ := r.anchor
  obtain ⟨j,js,v⟩ := g.anchor
  have := r.band j (by omega)
  have := g.band i (by omega)
  omega
lemma Front.room (r : Front z s k B) (sb : s < b) :
    s+B ≤ b := by
  have kb : k+1+B ≤ b := by
    obtain ⟨i,is',e⟩ := r.anchor
    have := bound z (show i < b+1 by omega); omega
  let f := fun i => if atN z i ≤ k then atN z i else atN z i - B
  have e : ∀ i, i ≤ s → push k B (f i) = atN z i := by
    intro i hi
    have := r.band i hi
    unfold push f; split_ifs <;> omega
  have c : (Finset.range (s+1)).card ≤ (Finset.range (b-B+1)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro i hi
      have := Finset.mem_range.mp hi
      have := bound z (show i < b+1 by omega)
      apply Finset.mem_range.mpr; unfold f; split <;> omega
    · intro i hi j hj eq
      have := Finset.mem_range.mp hi
      have := Finset.mem_range.mp hj
      exact inj z (by omega) (by omega) (by rw [← e i (by omega),← e j (by omega),eq])
  rw [Finset.card_range,Finset.card_range] at c
  omega
lemma locate (h : Shape z (k+1+l) w) (size : b = k+1+l+(n+1)) (small : l ≤ 1) :
    ∃ s B, Front z s k B ∧ k < s ∧ s+1+l < b ∧ l < B ∧ s+B ≤ b := by
  obtain ⟨s,sb,p⟩ := onto z (show k < b+1 by omega)
  have tip := h.tip
  have fst := h.fst
  have lst := h.lst
  have s0 : s ≠ 0 := by rintro rfl; omega
  have st : s < b := by
    by_contra! e; have t : s = b := by omega
    rw [t] at p; omega
  have ht : s+1 < b := by
    by_contra! e; rw [show s = b-1 by omega] at p; omega
  have all : ∀ i, i ≤ b → atN z i ≤ k → i ≤ s := by
    intro i ib ii
    by_contra! gt
    have v : i < b := by
      by_contra! e; rw [show i=b by omega] at ii; omega
    have := h.ord s i gt v (by omega) (by omega)
    omega
  have ks : k < s := by
    let f := fun i : ℕ => (z.symm ⟨if i ≤ k then i else 0,by split <;> omega⟩).val
    have E : ∀ i, i ≤ k → atN z (f i) = i := by
      intro i hi; unfold f; rw [readFin,Equiv.apply_symm_apply]; simp [hi]
    have c : (Finset.range (k+1)).card ≤ (Finset.range s).card := by
      apply Finset.card_le_card_of_injOn (fun i => f i - 1)
      · intro i hi
        have e := E i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
        have t : f i ≤ b := Nat.le_of_lt_succ (Fin.isLt _)
        have := Finset.mem_range.mp hi
        have := all (f i) t (by omega)
        apply Finset.mem_range.mpr; change f i - 1 < s; omega
      · intro i hi j hj eq
        have := Finset.mem_range.mp hi
        have := Finset.mem_range.mp hj
        have e := E i (by omega)
        have g := E j (by omega)
        have u : f i ≠ 0 := by intro r; rw [r] at e; omega
        have v : f j ≠ 0 := by intro r; rw [r] at g; omega
        change f i - 1 = f j - 1 at eq
        rw [show f i = f j by omega] at e; omega
    rw [Finset.card_range,Finset.card_range] at c; omega
  have more : s+1+l < b := by
    by_cases u : l = 0
    · omega
    obtain ⟨i,ib,v⟩ := onto z (show k+l < b+1 by omega)
    have lt : i < b := by
      by_contra! t; rw [show i=b by omega] at v; omega
    have si : s < i := by
      by_contra! e
      rcases e.eq_or_lt with e|e
      · rw [e] at v; omega
      have := h.ord i s e st (by omega) (by omega); omega
    have a := h.gap s st (by omega)
    have e : i ≠ s+1 := by intro eq; rw [eq] at v; omega
    have f : i ≠ b-1 := by intro eq; rw [eq] at v; omega
    omega
  let U := (Finset.range s).filter (fun i => k+1+l < atN z i)
  have non : U.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),fst⟩⟩
  obtain ⟨u,hu,least⟩ := Finset.exists_min_image U (atN z) non
  obtain ⟨us,high⟩ := Finset.mem_filter.mp hu
  have us := Finset.mem_range.mp us
  let B := atN z u - (k+1)
  have eq : atN z u = k+1+B := by unfold B; omega
  have r : Front z s k B := by
    refine ⟨p,⟨u,us,eq⟩,?_,all⟩
    intro i hi
    by_cases low : atN z i ≤ k
    · exact Or.inl low
    have lt : i < s := by
      by_contra! f; rw [show i=s by omega] at low; omega
    have big : k+1+l < atN z i := by
      by_contra! e; have := h.ord i s lt st e (by omega); omega
    exact Or.inr (eq ▸ least i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,big⟩))
  exact ⟨s,B,r,ks,more,by omega,r.room st⟩
end LastCode
noncomputable section
namespace LastCode
variable {b n k l w D c : ℕ} {z : P (b+1)}
def posE (k D c : ℕ) := k+D-(c-1)
def labelE (z : P (b+1)) (k D c : ℕ) :=
  0 < D ∧ c ≤ D ∧ D ≤ b-k-1 ∧ posE k D c + c ≤ b ∧
    Front z (posE k D c) k (b-(posE k D c+c)) ∧ posE k D c < b
lemma label_unique {A a : ℕ} (p : labelE z k D c) (q : labelE z k A a) :
    D = A ∧ c = a := by
  obtain ⟨_,_,_,_,u,h⟩ := p
  obtain ⟨_,_,_,_,v,g⟩ := q
  obtain ⟨e,f⟩ := u.unique v h g
  unfold posE at *
  omega
lemma label_exists (h : Shape z (k+1+l) w) (size : b = k+1+l+(n+1)) (small : l ≤ 1) :
    ∃ D, D < n+1 ∧ ∃ c, c < D+1 ∧ labelE z k D c := by
  obtain ⟨s,B,r,ks,more,lo,room⟩ := locate h size small
  let c := b-B-s
  let D := s-k+(c-1)
  have eq : posE k D c = s := by unfold posE D; omega
  have e : s+c+B = b := by unfold c; omega
  have dn : D ≤ n := by unfold D; omega
  refine ⟨D,by omega,c,by unfold D; omega,by unfold D; omega,by unfold D; omega,
    by omega,by omega,?_,by omega⟩
  rw [eq,show b-(s+c)=B by omega]; exact r
def weightE (k w D c : ℕ) :=
  if D = 0 then 0 else coresE (posE k D c+c) (posE k D c) k w
def shared (k w D j : ℕ) :=
  ∑ c ∈ Finset.range (D+1), weightE k w D c * mult (c-1+1) j
theorem fixed_count (size : b = k+1+l+(n+1)) (small : l ≤ 1)
    (dn : D ≤ n) (cd : c ≤ D) (w : ℕ) :
    Nat.card {z : P (b+1) // SepObj z (k+1+l) w ∧ labelE z k D c} =
    weightE k w D c *
      ∑ j ∈ Finset.range (n-D+1), mult (c-1+1) j * entries l (n-D) j := by
  by_cases zero : D = 0
  · have : IsEmpty {z : P (b+1) // SepObj z (k+1+l) w ∧ labelE z k D c} :=
      ⟨fun z => by have := z.property.2.1; omega⟩
    rw [Nat.card_of_isEmpty,weightE,if_pos zero,zero_mul]
  let s := posE k D c
  have sx : s = k+D-(c-1) := rfl
  let t := n-D+1+l+(c-1)
  have tx : t = n-D+1+l+(c-1) := rfl
  let B := b-(s+c)
  have bx : B = b-(s+c) := rfl
  have dim : Dim b (s+c) t s B k := ⟨by omega,by omega,by omega,by omega,by omega⟩
  have tag : ∀ z : P (b+1), labelE z k D c ↔ Front z s k B := by
    intro z
    exact ⟨fun h => h.2.2.2.2.1,fun r => ⟨by omega,cd,by omega,by omega,r,by omega⟩⟩
  have eq : Nat.card {z : P (b+1) // SepObj z (k+1+l) w ∧ labelE z k D c} =
      Nat.card {z : P (b+1) // SepObj z (k+1+l) w ∧ Front z s k B} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun z => and_congr_right fun _ => tag z)
  rw [eq,cut_product dim (by omega) small (by omega),weightE,if_neg zero,← packed_formula _ _ _ small]
  unfold packed
  rw [show B = n-D+1+l+(c-1)+1-c by omega]
theorem paired_count (size : b = k+1+l+(n+1)) (small : l ≤ 1) (w : ℕ) :
    Nat.card {z : P (b+1) // SepObj z (k+1+l) w} = rows (entries l) (shared k w) n := by
  let part := fun D (z : P (b+1)) => SepObj z (k+1+l) w ∧ ∃ c, c < D+1 ∧ labelE z k D c
  rw [count_partition _ part (n+1) (by
    intro z
    exact ⟨fun h => by
      obtain ⟨D,hD,a⟩ := label_exists h.2 size small
      exact ⟨D,hD,h,a⟩, fun ⟨_,_,h,_⟩ => h⟩) (by
    rintro z D A ⟨_,_,_,p⟩ ⟨_,_,_,q⟩; exact (label_unique p q).1),rows]
  refine Finset.sum_congr rfl fun D hd => ?_
  have dn := Nat.le_of_lt_succ (Finset.mem_range.mp hd)
  rw [count_partition (part D) (fun c z => SepObj z (k+1+l) w ∧ labelE z k D c) (D+1)
    (by
      intro z
      exact ⟨fun ⟨h,c,t,p⟩ => ⟨c,t,h,p⟩,fun ⟨c,t,h,p⟩ => ⟨h,c,t,p⟩⟩)
    (fun _ _ _ p q => (label_unique p.2 q.2).2)]
  simp only [shared,Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.range (n-D+1))]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [fixed_count size small dn (Nat.le_of_lt_succ (Finset.mem_range.mp hc))]
  simp only [Finset.mul_sum,mul_assoc]
end LastCode
end
namespace LastCode
open OMA.S_oeis_a022558 (AvoidsPattern)
def Input {N : ℕ} (p : Equiv.Perm (Fin N)) (k m w : ℕ) :=
  AvoidsPattern p ![2,1,4,3] ∧ AvoidsPattern p ![4,1,5,2,6,3] ∧
  (∀ i : Fin N, i.val = k+m → (p i).val = k) ∧
  (∀ i j, i < j → (p i).val < k → (p j).val < k → p i < p j) ∧
  (∀ i j : Fin N, j.val = i.val+1 → (p i).val < k → k ≤ (p j).val) ∧
  (∀ i : Fin N, i.val = 0 → k ≤ (p i).val) ∧
  (∀ i : Fin N, i.val+2 = N → k ≤ (p i).val) ∧
  w ≤ N ∧ ∀ i j : Fin N, i < j → j.val < w → p i < p j
lemma match_input {k m b w : ℕ} (eq : b = k+m) (mb : 0 < m) (p : P (b+1)) :
    Input p k m w ↔ SepObj p k w := by
  constructor
  · rintro ⟨a,c,tip,ord,gap,fst,lst,len,run⟩
    have endval : atN p b = k := (readFin p (Fin.last b)).trans (tip _ eq)
    have ne : ∀ i, i < b → atN p i ≠ k :=
      fun i hi e => hi.ne (inj p (by omega) (by omega) (e.trans endval.symm))
    refine ⟨⟨a,c⟩,endval,?_,?_,?_,?_,len,?_⟩
    · intro i j ij jb il jl
      have := ne i (by omega)
      have := ne j jb
      let u : Fin (b+1) := ⟨i,by omega⟩
      let v : Fin (b+1) := ⟨j,by omega⟩
      have e := ord u v ij (by rw [← readFin]; change atN p i < k; omega)
        (by rw [← readFin]; change atN p j < k; omega)
      rw [Fin.lt_def,← readFin,← readFin] at e; exact e
    · intro i ib low
      let u : Fin (b+1) := ⟨i,by omega⟩
      let v : Fin (b+1) := ⟨i+1,by omega⟩
      have e := gap u v rfl (by rw [← readFin]; exact low)
      rw [← readFin] at e; exact e
    · have e := fst ⟨0,by omega⟩ rfl
      rw [← readFin] at e
      exact lt_of_le_of_ne e (Ne.symm (ne 0 (by omega)))
    · have e := lst ⟨b-1,by omega⟩ (by simp; omega)
      rw [← readFin] at e
      exact lt_of_le_of_ne e (Ne.symm (ne (b-1) (by omega)))
    · intro i j ij jw
      have e := run ⟨i,by omega⟩ ⟨j,by omega⟩ ij jw
      rw [Fin.lt_def,← readFin,← readFin] at e; exact e
  · rintro ⟨⟨a,c⟩,g⟩
    refine ⟨a,c,?_,?_,?_,?_,?_,g.len,?_⟩
    · intro i hi; rw [← readFin,hi,← eq,g.tip]
    · intro i j ij il jl
      rw [← readFin] at il jl
      have jb : j.val < b := by
        by_contra! e; rw [show j.val=b by omega,g.tip] at jl; omega
      rw [Fin.lt_def,← readFin,← readFin]
      exact g.ord _ _ ij jb il.le jl.le
    · intro i j ji il; rw [← readFin] at il
      rw [← readFin,ji]; exact g.gap _ (by omega) il
    · intro i h; rw [← readFin,h]; exact g.fst.le
    · intro i h; rw [← readFin,show i.val=b-1 by omega]; exact g.lst.le
    · intro i j ij jw; rw [Fin.lt_def,← readFin,← readFin]; exact g.run _ _ ij jw
theorem exact_rows (k l n w : ℕ) (small : l ≤ 1) :
    Nat.card {p : P (k+1+l+1+(n+1)) // Input p (k+1+l) (n+1) w} =
      rows (entries l) (shared k w) n := by
  refine Eq.trans ?_ (paired_count (b:=k+1+l+1+n) (by omega) small w)
  exact Nat.card_congr (Equiv.subtypeEquivRight fun p => match_input (b:=k+1+l+1+n) (by omega) (by omega) p)
theorem finite_pair : FinitePair := by
  intro E h k w
  refine ⟨shared k w,fun n => ?_⟩
  rw [h,h]
  exact ⟨congrArg Nat.cast (exact_rows k 0 n w (by omega)),
    congrArg Nat.cast (exact_rows k 1 n w (by omega))⟩
theorem H2_proved : H2 := H2_of_finite_pair finite_pair
end LastCode
namespace SkewTransfer
open PowerSeries
open OMA.S_oeis_a022558 (AvoidsPattern)
def H1 : Prop :=
  let C₀ := fun (n : ℕ) (p : Equiv.Perm (Fin n)) =>
    AvoidsPattern p ![2,1,4,3] ∧ AvoidsPattern p ![4,1,5,2,6,3]
  let J := fun (n : ℕ) (p : Equiv.Perm (Fin (n+1))) =>
    Nat.card {i : Fin (n+1) // p.symm (Fin.last n) < i ∧
      ∀ u v, p.symm (Fin.last n) < u → u < i → i ≤ v → p v < p u}
  let A := fun (j : ℕ) => mk fun n =>
    (Nat.card {p : Equiv.Perm (Fin (n+1)) // C₀ _ p ∧ J n p = j} : ℤ)
  let B := fun (j : ℕ) => mk fun n =>
    (Nat.card {p : Equiv.Perm (Fin (n+1)) // C₀ _ p ∧ J n p = j ∧
      p.symm (Fin.last n) ≤ p.symm 0} : ℤ)
  ∀ h : ℕ → ℤ, (∀ n, h n = (Nat.card {p : Equiv.Perm (Fin n) // C₀ n p} : ℤ)) →
    let F := mk h
    let H := mk (fun n => h (n+1))
    ∃ Y : PowerSeries ℤ, H * Y = H - F ∧
      (∀ j, A j = F * Y ^ j) ∧ (∀ j, B j = Y ^ j)
def H2 : Prop :=
  let C₀ := fun (n : ℕ) (p : Equiv.Perm (Fin n)) =>
    AvoidsPattern p ![2,1,4,3] ∧ AvoidsPattern p ![4,1,5,2,6,3]
  let J := fun (n : ℕ) (p : Equiv.Perm (Fin (n+1))) =>
    Nat.card {i : Fin (n+1) // p.symm (Fin.last n) < i ∧
      ∀ u v, p.symm (Fin.last n) < u → u < i → i ≤ v → p v < p u}
  let A := fun (j : ℕ) => mk fun n =>
    (Nat.card {p : Equiv.Perm (Fin (n+1)) // C₀ _ p ∧ J n p = j} : ℤ)
  let B := fun (j : ℕ) => mk fun n =>
    (Nat.card {p : Equiv.Perm (Fin (n+1)) // C₀ _ p ∧ J n p = j ∧
      p.symm (Fin.last n) ≤ p.symm 0} : ℤ)
  ∀ E : ℕ → ℕ → ℕ → ℤ,
    (∀ k m w, E k m w = (Nat.card {p : Equiv.Perm (Fin (k+1+m)) //
      AvoidsPattern p ![2,1,4,3] ∧ AvoidsPattern p ![4,1,5,2,6,3] ∧ (∀ i : Fin (k+1+m), i.val = k+m → (p i).val = k) ∧
      (∀ i j, i < j → (p i).val < k → (p j).val < k → p i < p j) ∧
      (∀ i j : Fin (k+1+m), j.val = i.val+1 → (p i).val < k → k ≤ (p j).val) ∧
      (∀ i : Fin (k+1+m), i.val = 0 → k ≤ (p i).val) ∧
      (∀ i : Fin (k+1+m), i.val+2 = k+1+m → k ≤ (p i).val) ∧
      w ≤ k+1+m ∧ ∀ i j : Fin (k+1+m), i < j → j.val < w → p i < p j} : ℤ)) →
    ∀ k w N : ℕ,
      let e := fun r => mk fun n => E r (n+1) w
      ∃ (r : ℕ → PowerSeries ℤ) (u v : PowerSeries ℤ),
        e (k+1) = (∑ j ∈ Finset.range N, r j * A j) + X^N * u ∧
        X * (e (k+2) + 2 * e (k+1)) =
          (∑ j ∈ Finset.range N, r j * (A j - B j + B (j+1))) + X^N * v
lemma geometric_transfer {A B : ℕ → PowerSeries ℤ} {F H Y : PowerSeries ℤ}
    (hy : H * Y = H - F) (ha : ∀ j, A j = F * Y ^ j) (hb : ∀ j, B j = Y ^ j)
    (j : ℕ) : H * (A j - B j + B (j+1)) = (H-1) * A j := by
  rw [ha, hb, hb, pow_succ']
  calc
    _ = (H * F - H + H * Y) * Y ^ j := by ring
    _ = _ := by rw [hy]; ring
lemma transfer {A B : ℕ → PowerSeries ℤ} {F H Y P Q : PowerSeries ℤ}
    (hy : H * Y = H - F) (ha : ∀ j, A j = F * Y ^ j) (hb : ∀ j, B j = Y ^ j)
    (mix : ∀ N : ℕ, ∃ (r : ℕ → PowerSeries ℤ) (u v : PowerSeries ℤ),
        P = (∑ j ∈ Finset.range N, r j * A j) + X^N * u ∧
        X * (Q + 2 * P) =
          (∑ j ∈ Finset.range N, r j * (A j - B j + B (j+1))) + X^N * v) :
    H * (X * (Q + 2 * P)) = (H-1) * P := by
  apply PowerSeries.ext
  intro n
  obtain ⟨r,u,v,hp,hq⟩ := mix (n+1)
  rw [hq, hp, mul_add, mul_add (H-1), mul_left_comm H (X ^ (n+1)),
    mul_left_comm (H-1) (X ^ (n+1)), map_add, map_add, coeff_X_pow_mul',
    coeff_X_pow_mul', if_neg (Nat.not_succ_le_self n), if_neg (Nat.not_succ_le_self n)]
  rw [Finset.mul_sum, Finset.mul_sum]
  have hs : (∑ j ∈ Finset.range (n+1), H * (r j * (A j - B j + B (j+1)))) =
      ∑ j ∈ Finset.range (n+1), (H-1) * (r j * A j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm H, geometric_transfer hy ha hb, mul_left_comm (H-1)]
  rw [hs]
lemma extract {h : ℕ → ℤ} {p q : ℕ → ℤ}
    (hzero : h 1 = 1)
    (eq : mk (fun n => h (n+1)) * (X * (mk q + 2 * mk p)) =
      (mk (fun n => h (n+1)) - 1) * mk p) (m : ℕ) :
    ∑ j ∈ Finset.range (m+1), h (j+1) * q (m-j) =
    ∑ j ∈ Finset.range (m+1), (h (j+2) - 2 * h (j+1)) * p (m-j) := by
  let H := mk fun n => h (n+1)
  let L := mk fun n => h (n+2)
  have shift : H - 1 = X * L := by
    apply PowerSeries.ext
    intro n
    cases n with
    | zero => rw [map_sub, coeff_zero_one, coeff_zero_X_mul, show coeff 0 H = h 1 from coeff_mk _ _, hzero, sub_self]
    | succ n => rw [map_sub, coeff_one, if_neg (Nat.succ_ne_zero n), sub_zero, coeff_succ_X_mul]
                simp only [H, L, coeff_mk]
  have heq : X * (H * mk q) = X * ((L - 2 * H) * mk p) := by
    change H * (X * (mk q + 2 * mk p)) = (H-1) * mk p at eq
    rw [shift] at eq
    calc
      _ = H * (X * (mk q + 2 * mk p)) - X * (2 * H * mk p) := by ring
      _ = _ := by rw [eq]; ring
  have e := congrArg (coeff (m+1)) heq
  rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i H * coeff j (mk q)),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (L - 2 * H) * coeff j (mk p))] at e
  simp only [H,L,map_sub,two_mul,map_add,coeff_mk] at e
  simpa only [two_mul] using e
theorem main : H1 → H2 → OMA.R_oeis_a022558_R1_H2_R1_H3_R1.H2 := by
  intro dist mix h E hh hE k m w
  have hc : ∀ n, h n 0 = (Nat.card {p : Equiv.Perm (Fin n) //
      AvoidsPattern p ![2,1,4,3] ∧ AvoidsPattern p ![4,1,5,2,6,3]} : ℤ) := by
    intro n
    rw [hh]
    simp
  obtain ⟨Y,hy,ha,hb⟩ := dist (fun n => h n 0) hc
  have h1 : h 1 0 = 1 := by
    rw [hc]
    have h4 : ∀ p : Equiv.Perm (Fin 1), AvoidsPattern p ![2,1,4,3] := by
      rintro p ⟨f,_⟩
      have := f.injective (Subsingleton.elim (f 0) (f 1))
      exact absurd this (by decide)
    have h6 : ∀ p : Equiv.Perm (Fin 1), AvoidsPattern p ![4,1,5,2,6,3] := by
      rintro p ⟨f,_⟩
      have := f.injective (Subsingleton.elim (f 0) (f 1))
      exact absurd this (by decide)
    simp [h4,h6]
  cases m with
  | zero => simp
  | succ m =>
    have e := extract (h := fun n => h n 0) (p := fun n => E (k+1) (n+1) w)
      (q := fun n => E (k+2) (n+1) w) h1 (transfer hy ha hb (mix E hE k w)) m
    have hs : ∀ j ∈ Finset.range (m+1), m+1-j = m-j+1 := by
      intro j hj
      have := Finset.mem_range.mp hj
      omega
    refine Eq.trans (Finset.sum_congr rfl ?_) (e.trans (Finset.sum_congr rfl ?_))
    · intro j hj
      rw [hs j hj]
    · intro j hj
      rw [hs j hj]
end SkewTransfer
theorem sub_H2 : OMA.R_oeis_a022558_R1_H2_R1_H3_R1.H2 :=
  SkewTransfer.main LastCode.H1 LastCode.H2_proved
end
theorem OMA.solution : OMA.R_oeis_a022558_R1_H2_R1.H3 :=
  OMA.R_oeis_a022558_R1_H2_R1_H3_R1.main sub_H1 sub_H2
