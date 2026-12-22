import OMAStatements.S_arxiv_1810_00993

/-!
For a finite set of letters, count words by descents and odd-order permutations
by the sum of their cyclic minima. In each case introduce a second polynomial
which gives an object of degree d the complementary degree n - d.

The products of the ordinary and complementary families agree under subset
convolution. For ballot words this follows by cutting an arbitrary word at its
first or last minimum height. For odd-order permutations it follows by removing
the cycle of the largest letter. Finally the ballot and cycle bounds separate
ordinary and complementary degrees on every nonempty set of letters.
-/

namespace OMA.S_arxiv_1810_00993.Proof
open Finset
variable {α R : Type*} [DecidableEq α] [CommRing R]

/-- Multiply families of weights by splitting the label set between the two factors. -/
def conv (f g : Finset α → R) (s : Finset α) : R :=
  ∑ p ∈ s.powerset, f p * g (s \ p)

lemma q91 (f g : Finset α → R) : conv f g = conv g f := by
  funext s
  apply sum_nbij' (s \ ·) (s \ ·) <;> simp only [mem_powerset]
  · exact fun _ _ => sdiff_subset
  · exact fun _ _ => sdiff_subset
  · intro p hp; ext i; simp_all
  · intro p hp; ext i; simp_all
  · intro p hp; rw [mul_comm]; congr 2; ext i; simp_all

lemma q84 (f g h : Finset α → R) : conv (conv f g) h = conv f (conv g h) := by
  funext s
  simp only [conv, sum_mul, mul_sum, sum_sigma']
  apply sum_nbij' (fun (z : (_ : Finset α) × Finset α) => ⟨z.2,z.1 \ z.2⟩)
    (fun z => ⟨z.1 ∪ z.2,z.1⟩) <;> simp only [mem_sigma, mem_powerset, and_imp]
  · intro z h₁ h₂; refine ⟨h₂.trans h₁, ?_⟩; intro i hi; simp only [mem_sdiff] at *; exact ⟨h₁ hi.1,hi.2⟩
  · intro z h₁ h₂; exact ⟨union_subset h₁ (h₂.trans sdiff_subset),subset_union_left⟩
  · rintro ⟨a,b⟩ ha hb; simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]
    ext i; simp; grind
  · rintro ⟨a,b⟩ ha hb; congr 1; ext i; simp; grind
  · rintro ⟨a,b⟩ ha hb; rw [mul_assoc]
    congr 3; ext i; simp; grind

lemma q67 (f g h : Finset α → R) :
    conv f (g+h) = conv f g + conv f h := by
  funext s; simp [conv, mul_add, sum_add_distrib]

def delta (b : R) (s : Finset α) : R := if s=∅ then b else 0

lemma q53 (b : R) (f : Finset α → R) :
    conv (delta b) f = fun s => b * f s := by
  funext s; simp [conv, delta, ite_mul]

lemma q85 {s : Finset α} {f g f' g' : Finset α → R}
    (hf : ∀ u ⊆ s, f u = f' u) (hg : ∀ u ⊆ s, g u = g' u) :
    conv f g s = conv f' g' s := by
  exact sum_congr rfl fun u hu => congrArg₂ _ (hf u (mem_powerset.mp hu)) (hg _ sdiff_subset)

lemma q79 (f g : Finset α → R) {s : Finset α} {m : α} (hm : m ∉ s) :
    conv f g (insert m s) = conv (fun p => f (insert m p)) g s +
      conv f (fun p => g (insert m p)) s := by
  classical
  rw [conv, powerset_insert, sum_union]
  · rw [sum_image]
    · rw [add_comm]; congr 1
      · apply sum_congr rfl; intro p hp
        have hm' : m ∉ p := fun h => hm (mem_powerset.mp hp h)
        congr 2; ext i; simp; grind
      · apply sum_congr rfl; intro p hp
        have hm' : m ∉ p := fun h => hm (mem_powerset.mp hp h)
        congr 2; ext i; simp; grind
    · intro a ha b hb he
      have aa : m ∉ a := fun h => hm (mem_powerset.mp ha h)
      have bb : m ∉ b := fun h => hm (mem_powerset.mp hb h)
      simpa [aa,bb] using congrArg (fun u : Finset α => u.erase m) he
  · rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hb
    exact hm (mem_powerset.mp ha (mem_insert_self _ _))

def Family (α R : Type*) := Finset α → R

instance : CoeFun (Family α R) (fun _ => Finset α → R) := ⟨fun f => f⟩

instance : Add (Family α R) := ⟨fun f g s => f s + g s⟩
instance : Neg (Family α R) := ⟨fun f s => -f s⟩
instance : Zero (Family α R) := ⟨fun _ => 0⟩
instance : One (Family α R) := ⟨delta 1⟩
instance : Mul (Family α R) := ⟨conv⟩
instance : CommRing (Family α R) :=
  CommRing.ofMinimalAxioms (fun _ _ _ => funext fun _ => add_assoc ..)
    (fun _ => funext fun _ => zero_add _) (fun _ => funext fun _ => neg_add_cancel _)
    q84 q91 (fun f => (q53 (1 : R) f).trans (funext fun _ => one_mul _))
    q67

def scalar (t : R) : Family α R := delta t
lemma q86 (t : R) (f : Family α R) (s : Finset α) :
    ((scalar t : Family α R) * f) s = t * f s := congrFun (q53 t f) s

/-- Restrict a family to the subsets of a fixed alphabet. -/
def clip (s : Finset α) (f : Family α R) : Family α R := fun u => if u ⊆ s then f u else 0

/-- Evaluate on subsets enlarged by one distinguished label. For a fresh label this obeys the product rule. -/
def deriv (s : Finset α) (m : α) (f : Family α R) : Family α R :=
  clip s (fun u => f (insert m u))

lemma q20 {s : Finset α} {f g : Family α R} (h : ∀ u ⊆ s, f u = g u) :
    clip s f = clip s g := by funext u; by_cases hu : u ⊆ s <;> simp [clip, hu, h]

lemma q54 {s u : Finset α} (hu : u ⊆ s) (f : Family α R) : clip s f u = f u := if_pos hu

@[simp] lemma q17 (s : Finset α) (f g : Family α R) :
    clip s (f+g) = clip s f + clip s g := by
  funext u; change (if u⊆s then f u+g u else 0) = _+_
  by_cases h : u ⊆ s <;> simp [clip,h]

@[simp] lemma q24 (s : Finset α) (f : Family α R) :
    clip s (-f) = -clip s f := by
  funext u; change (if u⊆s then -f u else 0) = -_
  by_cases h : u ⊆ s <;> simp [clip,h]

@[simp] lemma q21 (s : Finset α) (t : R) : clip s (scalar t) = scalar t := by
  funext u; by_cases hu : u=∅ <;> simp [clip, scalar, delta, hu]

lemma q92 (s : Finset α) (f g : Family α R) (u : Finset α) :
    conv (clip s f) (clip s g) u = clip s (f*g) u := by
  by_cases hu : u ⊆ s
  · rw [q54 hu]; apply q85
    · exact fun p hp => q54 (hp.trans hu) f
    · exact fun p hp => q54 (hp.trans hu) g
  · simp only [clip, if_neg hu, conv]
    apply sum_eq_zero; intro p hp
    by_cases h : p ⊆ s
    · have h' : ¬ u \ p ⊆ s := fun hh => hu (fun j hj => by
          by_cases hjp : j∈p
          · exact h hjp
          · exact hh (mem_sdiff.mpr ⟨hj,hjp⟩))
      simp [h']
    · simp [h]

@[simp] lemma q13 (s : Finset α) (f g : Family α R) :
    clip s (f*g) = clip s f * clip s g := funext fun u => (q92 s f g u).symm

@[simp] lemma q55 (s : Finset α) (m : α) (f g : Family α R) :
    deriv s m (f+g) = deriv s m f + deriv s m g := q17 s _ _

@[simp] lemma q48 (s : Finset α) (m : α) (f : Family α R) :
    deriv s m (-f) = -deriv s m f := q24 s _

@[simp] lemma q25 (s : Finset α) (m : α) (t : R) :
    deriv s m (scalar t) = 0 := by funext u; simp [deriv, clip, scalar, delta]; rfl

lemma q22 {s : Finset α} {m : α} (hm : m ∉ s) (f g : Family α R) :
    deriv s m (f*g) = deriv s m f * clip s g + clip s f * deriv s m g := by
  unfold deriv
  let df : Family α R := fun u => f (insert m u)
  let dg : Family α R := fun u => g (insert m u)
  trans clip s (df*g + f*dg)
  · apply q20; exact fun u hu => q79 f g (fun h => hm (hu h))
  · simp only [q17, q13]; rfl

lemma q29 {s : Finset α} {m : α} {f g : Family α R}
    (h : clip s f = clip s g) (d : deriv s m f = deriv s m g) :
    clip (insert m s) f = clip (insert m s) g := by
  apply q20; intro u hu
  by_cases hm : m ∈ u
  · have hsub : u.erase m ⊆ s := by intro i hi; have := hu (mem_erase.mp hi).2; grind
    simpa [deriv, clip, hsub, insert_erase hm] using congrFun d (u.erase m)
  · have hsub : u ⊆ s := by intro i hi; have := hu hi; grind
    simpa [clip, hsub] using congrFun h u

end OMA.S_arxiv_1810_00993.Proof

namespace OMA.S_arxiv_1810_00993.Proof
open Finset
variable {α : Type*} [Inhabited α]

lemma q7 (l : List α) {i : ℕ} (h : i < l.length) : l[i]! = l[i] := getElem!_pos l i h

variable [LinearOrder α]

def step (l : List α) (i : ℕ) : ℕ := if l[i+1]! < l[i]! then 1 else 0

def count (l : List α) (i : ℕ) : ℕ := ∑ j ∈ range i, step l j

def height (l : List α) (i : ℕ) : ℤ := (i : ℤ) - 2 * (count l i : ℤ)

def desc (l : List α) := count l (l.length - 1)

def ballot (l : List α) : Prop := ∀ i < l.length, 0 ≤ height l i

instance (l : List α) : Decidable (ballot l) := by unfold ballot; infer_instance

@[simp] lemma count_zero (l : List α) : count l 0 = 0 := by simp [count]
lemma count_succ (l : List α) (i : ℕ) : count l (i+1) = count l i + step l i :=
  sum_range_succ _ _
@[simp] lemma q80 (l : List α) : height l 0 = 0 := by simp [height]
lemma q5 (l : List α) (i : ℕ) :
    height l (i+1) = height l i + 1 - 2 * (step l i : ℤ) := by
  simp [height, count_succ]; ring

lemma step_take (l : List α) {i k : ℕ} (hi : i+1 < k) (hk : k ≤ l.length) :
    step (l.take k) i = step l i := by
  unfold step
  have a : i + 1 < (l.take k).length := by simp; omega
  have b : i < (l.take k).length := by omega
  simp only [q7 (l.take k) a, q7 (l.take k) b, q7 l (show i+1 < l.length by omega),
    q7 l (show i < l.length by omega), List.getElem_take]

lemma q14 (l : List α) {i k : ℕ} (hi : i < k) (hk : k ≤ l.length) :
    height (l.take k) i = height l i := by
  unfold height count
  congr 3
  exact sum_congr rfl fun j hj => step_take _ (by have := mem_range.mp hj; omega) hk

lemma step_drop (l : List α) {i k : ℕ} (h : k+i+1 < l.length) :
    step (l.drop k) i = step l (k+i) := by
  unfold step
  have a : i+1 < (l.drop k).length := by simp; omega
  have b : i < (l.drop k).length := by omega
  simp only [q7 (l.drop k) a, q7 (l.drop k) b, q7 l (show k+(i+1) < l.length by omega),
    q7 l (show k+i < l.length by omega), List.getElem_drop, Nat.add_assoc]

lemma q28 (l : List α) {k i : ℕ} (h : k+i < l.length) :
    height (l.drop k) i = height l (k+i) - height l k := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [q5, ih (by omega), Nat.add_succ, q5, step_drop _ (by omega)]
    ring

lemma q73 (l : List α) (hl : l.Nodup) {i : ℕ} (hi : i+1 < l.length) :
    step l.reverse i + step l (l.length - 2 - i) = 1 := by
  have a : i + 1 < l.reverse.length := by simpa
  have b : i < l.reverse.length := by omega
  have c : l.length - 2 - i + 1 < l.length := by omega
  have d : l.length - 2 - i < l.length := by omega
  have e : l.length - 1 - (i+1) = l.length - 2 - i := by omega
  have f : l.length - 1 - i = l.length - 2 - i + 1 := by omega
  have ne : l[l.length-2-i] ≠ l[l.length-2-i+1] := by
    intro he
    have := (hl.getElem_inj_iff.mp he)
    omega
  simp only [step, q7 l.reverse a, q7 l.reverse b, q7 l c,
    q7 l d, List.getElem_reverse, e, f]
  split <;> split <;> simp_all <;> order

lemma q18 (l : List α) (hl : l.Nodup) {i : ℕ} (hi : i < l.length) :
    height l.reverse i = height l (l.length - 1 - i) - height l (l.length - 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := q73 l hl hi
    have e : l.length-1-i = l.length-2-i + 1 := by omega
    have f : l.length-1-(i+1) = l.length-2-i := by omega
    rw [q5, ih (by omega), e, q5, f]
    omega

lemma q64 (l : List α) (hl : l.Nodup) {k : ℕ} (hk : k ≤ l.length) :
    ballot (l.take k).reverse ↔ ∀ j < k, height l (k-1) ≤ height l j := by
  have len : (l.take k).length = k := by simp [hk]
  simp only [ballot, List.length_reverse, len]
  constructor
  · intro h j hj
    specialize h (k-1-j) (by omega)
    rw [q18 (l.take k) hl.take (by omega), len,
      show k-1-(k-1-j)=j by omega, q14 _ hj hk, q14 _ (by omega) hk] at h
    omega
  · intro h i hi
    rw [q18 (l.take k) hl.take (by omega), len, q14 _ (by omega) hk,
      q14 _ (by omega) hk]
    have := h (k-1-i) (by omega)
    omega

lemma q81 (l : List α) {k : ℕ} (hk : k ≤ l.length) :
    ballot (l.drop k) ↔ ∀ j, k ≤ j → j < l.length → height l k ≤ height l j := by
  simp only [ballot, List.length_drop]
  constructor
  · intro h j hj hj'
    specialize h (j-k) (by omega)
    rw [q28 _ (by omega), show k+(j-k)=j by omega] at h
    omega
  · intro h i hi
    rw [q28 _ (by omega)]
    have := h (k+i) (by omega) (by omega)
    omega

lemma extrema {n : ℕ} (hn : 0 < n) (h : ℕ → ℤ) :
    ∃ a b, a ≤ b ∧ b < n ∧ (∀ j < n, h a ≤ h j) ∧ h b = h a ∧
      (∀ j < a, h a < h j) ∧ (∀ j, b < j → j < n → h b < h j) := by
  obtain ⟨x,hx,hmin⟩ := (range n).exists_min_image h ⟨0, mem_range.mpr hn⟩
  let s := (range n).filter fun i => h i = h x
  have hs : s.Nonempty := ⟨x, mem_filter.mpr ⟨hx,rfl⟩⟩
  have ha := mem_filter.mp (s.min'_mem hs)
  have hb := mem_filter.mp (s.max'_mem hs)
  refine ⟨s.min' hs, s.max' hs, s.min'_le _ (s.max'_mem hs), mem_range.mp hb.1, ?_,
    hb.2.trans ha.2.symm, ?_, ?_⟩
  · intro j hj; rw [ha.2]; exact hmin _ (mem_range.mpr hj)
  · intro j hj
    have hjn : j ∈ range n := mem_range.mpr (lt_trans hj (mem_range.mp ha.1))
    rw [ha.2]
    apply lt_of_le_of_ne (hmin j hjn)
    intro e
    exact hj.not_ge (s.min'_le _ (mem_filter.mpr ⟨hjn,e.symm⟩))
  · intro j hj hjn
    rw [hb.2]
    apply lt_of_le_of_ne (hmin j (mem_range.mpr hjn))
    intro e
    exact hj.not_ge (s.le_max' _ (mem_filter.mpr ⟨mem_range.mpr hjn,e.symm⟩))

def q30 (l : List α) (k : ℕ) := k - desc (l.take k).reverse + desc (l.drop k)

lemma q74 (l : List α) : q30 l 0 = desc l := by simp [q30]

lemma q46 (l : List α) (hl : l.Nodup) (hn : 0 < l.length) :
    desc l.reverse + desc l = l.length - 1 := by
  have h := q18 l hl (i := l.length-1) (by omega)
  rw [Nat.sub_self, q80] at h
  simp only [desc, List.length_reverse, height] at *
  omega

lemma q87 (l : List α) (hl : l.Nodup) (hn : 0 < l.length) :
    q30 l l.length = desc l + 1 := by
  have h := q46 l hl hn
  simp [q30, desc, count] at *; omega

lemma q36 (l : List α) (hl : l.Nodup) {k : ℕ} (hk : 0 < k) (hn : k < l.length) :
    q30 l k + step l (k-1) = desc l + 1 := by
  have len : (l.take k).length = k := by simp [hn.le]
  have a := q46 (l.take k) hl.take (by omega)
  have b := q14 l (i := k-1) (by omega) hn.le
  have c := q28 l (k := k) (i := l.length - k - 1) (by omega)
  have d := q5 l (k-1)
  rw [show k-1+1=k by omega] at d
  rw [show k+(l.length-k-1)=l.length-1 by omega] at c
  simp only [q30, height, desc, List.length_reverse, List.length_drop, len] at *
  omega

lemma q15 (l : List α) {k : ℕ} (hk : 0 < k) :
    (step l (k-1) = 0 ∧ height l (k-1) < height l k) ∨
      (step l (k-1) = 1 ∧ height l k < height l (k-1)) := by
  have h := q5 l (k-1)
  rw [show k-1+1=k by omega] at h
  unfold step at *
  split at h <;> simp_all
  omega

/-- Reverse the letters before a cut. Both pieces are ballot precisely at the cut before
the first minimum or after the last minimum. Their respective degrees are d and d + 1. -/
lemma q97 {R : Type*} [Semiring R] (t : R) (l : List α) (hl : l.Nodup)
    (hn : 0 < l.length) :
    ∑ k ∈ range (l.length+1), (if ballot (l.take k).reverse ∧ ballot (l.drop k)
      then t ^ q30 l k else 0) = t ^ desc l + t ^ (desc l + 1) := by
  classical
  obtain ⟨a,b,hab,hbn,hmin,heq,hfirst,hlast⟩ := extrema hn (height l)
  have hat : a < l.length := by omega
  have cuts (k : ℕ) (hk : k ≤ l.length) :
      ballot (l.take k).reverse ∧ ballot (l.drop k) ↔ k=a ∨ k=b+1 := by
    rw [q64 _ hl hk, q81 _ hk]
    constructor
    · rintro ⟨p,q⟩
      by_cases hka : k ≤ a
      · have hh := q a hka hat
        exact Or.inl (by by_contra! h; have := hfirst k (by omega); omega)
      by_cases hbk : b < k
      · have hh := p b hbk
        exact Or.inr (by by_contra! h; have := hlast (k-1) (by omega) (by omega); omega)
      have hp := p a (by omega)
      have hq := q b (by omega) hbn
      have h₁ := hmin (k-1) (by omega)
      have h₂ := hmin k (by omega)
      rcases q15 l (k := k) (by omega) with h | h <;> omega
    · rintro (rfl | rfl)
      · refine ⟨fun j hj => ?_, fun j _ hj => hmin j hj⟩
        have h := hfirst j hj
        have h' := hfirst (k-1) (by omega)
        have h'' := q5 l (k-1)
        rw [show k-1+1=k by omega] at h''
        unfold step at h''; split at h'' <;> omega
      · refine ⟨fun j hj => ?_, fun j hj hjn => ?_⟩
        · simpa [heq] using hmin j (by omega)
        have h := hlast j (by omega) hjn
        have h' := hlast (b+1) (by omega) (by omega)
        have h'' := q5 l b
        unfold step at h''; split at h'' <;> omega
  have ea : q30 l a = desc l := by
    by_cases h : a = 0
    · simpa [h] using q74 l
    have h' := hfirst (a-1) (by omega)
    have e := q36 l hl (k := a) (by omega) hat
    rcases q15 l (k := a) (by omega) with h | h <;> omega
  have eb : q30 l (b+1) = desc l + 1 := by
    by_cases h : b+1=l.length
    · rw [h]; exact q87 l hl hn
    have h' := hlast (b+1) (by omega) (by omega)
    have e := q36 l hl (k := b+1) (by omega) (by omega)
    rcases q15 l (k := b+1) (by omega) with h | h <;>
      simp only [Nat.add_sub_cancel] at * <;> omega
  calc
    _ = ∑ k ∈ range (l.length+1), ((if k=a then t^desc l else 0) +
          (if k=b+1 then t^(desc l+1) else 0)) := by
      apply sum_congr rfl
      intro k hk
      simp only [cuts k (by have := mem_range.mp hk; omega)]
      by_cases h : k=a <;> by_cases h' : k=b+1 <;> simp_all
    _ = _ := by simp [sum_add_distrib, hat.le, Nat.succ_le_of_lt hbn]

end OMA.S_arxiv_1810_00993.Proof

namespace OMA.S_arxiv_1810_00993.Proof
open Finset
variable {α : Type*} [LinearOrder α]
variable {R : Type*} [CommRing R]

def words (s : Finset α) : Finset (List α) := (s.sort.permutations).toFinset

lemma q0 {s : Finset α} {l : List α} : l ∈ words s ↔ l.Nodup ∧ l.toFinset = s := by
  simp only [words, List.mem_toFinset, List.mem_permutations]
  have hf : s.sort.toFinset = s := by ext; simp
  have hn : s.sort.Nodup := by simp
  exact ⟨fun h => ⟨h.nodup_iff.mpr hn, (List.toFinset_eq_of_perm _ _ h).trans hf⟩,
    fun ⟨h,h'⟩ => List.perm_of_nodup_nodup_toFinset_eq h hn (h'.trans hf.symm)⟩

lemma q6 {s : Finset α} {l : List α} (h : l ∈ words s) : l.length = s.card := by
  obtain ⟨a,rfl⟩ := q0.mp h
  exact (List.toFinset_card_of_nodup a).symm

@[simp] lemma q82 : words (∅ : Finset α) = {[]} := by simp [words]

def parts (s : Finset α) : Finset (List α × List α) :=
  s.powerset.biUnion fun p => words p ×ˢ words (s \ p)

lemma mem_parts {s : Finset α} {a b : List α} :
    (a,b) ∈ parts s ↔ a++b ∈ words s := by
  simp only [parts, mem_biUnion, mem_powerset, mem_product, q0,
    List.nodup_append', List.toFinset_append]
  constructor
  · rintro ⟨p,hp,⟨ha,rfl⟩,hb,hb'⟩
    refine ⟨⟨ha,hb,?_⟩,?_⟩
    · intro x hx hy
      have h : x ∈ b.toFinset := by simpa using hy
      rw [hb'] at h; exact (mem_sdiff.mp h).2 (by simpa using hx)
    · rw [hb']; ext x; simp only [mem_union, mem_sdiff]; grind
  · rintro ⟨⟨ha,hb,hd⟩,rfl⟩
    refine ⟨a.toFinset,subset_union_left,⟨ha,rfl⟩,hb,?_⟩
    ext x; simp; specialize hd (a:=x); tauto

lemma q75 (s : Finset α) (F : List α → List α → R) :
    ∑ p ∈ parts s, F p.1 p.2 =
    ∑ u ∈ s.powerset, ∑ a ∈ words u, ∑ b ∈ words (s\u), F a b := by
  rw [parts, sum_biUnion]; swap
  · intro p hp q hq hpq; apply Finset.disjoint_left.mpr
    rintro ⟨a,b⟩ h h'
    exact hpq ((q0.mp (mem_product.mp h).1).2.symm.trans
        (q0.mp (mem_product.mp h').1).2)
  exact sum_congr rfl fun _ _ => sum_product _ _ _

lemma q93 (s : Finset α) (F : List α → List α → R) :
    ∑ p ∈ parts s, F p.1 p.2 =
    ∑ l ∈ words s, ∑ k ∈ range (l.length+1), F (l.take k) (l.drop k) := by
  rw [sum_sigma']
  apply sum_nbij' (fun p => ⟨p.1++p.2,p.1.length⟩)
    (fun z => (z.1.take z.2,z.1.drop z.2))
  · rintro ⟨a,b⟩ hp; simp [mem_parts.mp hp]
  · rintro ⟨l,k⟩ h; exact mem_parts.mpr (by simpa using (mem_sigma.mp h).1)
  · rintro ⟨a,b⟩ h; simp
  · rintro ⟨l,k⟩ h
    have hk := mem_range.mp (mem_sigma.mp h).2
    change k < l.length+1 at hk
    simp [show k ≤ l.length by omega]
  · rintro ⟨a,b⟩ h; simp

lemma q41 (s : Finset α) (F : List α → R) :
    ∑ l ∈ words s, F l.reverse = ∑ l ∈ words s, F l := by
  apply sum_nbij' List.reverse List.reverse <;> simp [q0]

/-- The empty word has weight one. Each nonempty Eulerian polynomial is multiplied by 1 + t. -/
def q2 (t : R) (E : Family α R) : Family α R := scalar (1+t) * E + scalar (-t)

lemma q16 (t : R) (E : Family α R) (s : Finset α) :
    q2 t E s = (1+t)*E s + (if s=∅ then -t else 0) := by
  change ((scalar (1+t) : Family α R) * E) s + _ = _
  rw [q86]; rfl

/-- On the right of a new maximum, a nonempty word gains one descent. -/
def q3 (t : R) (E : Family α R) : Family α R :=
  scalar t * E + scalar (1-t)

lemma tail_val (t : R) (E : Family α R) (s : Finset α) :
    q3 t E s = t*E s + (if s=∅ then 1-t else 0) := by
  change ((scalar t : Family α R)*E) s + _ = _; rw [q86]; rfl

lemma q68 {s : Finset α} {m : α} (hm : m ∉ s) {a b : List α} :
    a ++ m::b ∈ words (insert m s) ↔ a ++ b ∈ words s := by
  rw [q0, q0, List.nodup_middle, List.nodup_cons]
  have hh := List.toFinset_eq_of_perm _ _ (List.perm_middle (l₁:=a) (l₂:=b) (a:=m))
  rw [hh, List.toFinset_cons]
  constructor
  · rintro ⟨⟨hx,hn⟩,hs⟩
    refine ⟨hn,?_⟩
    have hx' : m ∉ (a++b).toFinset := by simpa using hx
    simpa only [erase_insert hx', erase_insert hm] using congrArg (fun u : Finset α => u.erase m) hs
  · rintro ⟨hn,hs⟩
    have hx : m ∉ (a++b).toFinset := hs ▸ hm
    exact ⟨⟨by simpa using hx,hn⟩,congrArg _ hs⟩

lemma q76 {s : Finset α} {m : α} (hm : m ∉ s) (F : List α → R) :
    ∑ l ∈ words (insert m s), F l = ∑ p ∈ parts s, F (p.1++m::p.2) := by
  symm
  apply sum_bij (fun (z : List α × List α) _ => z.1 ++ m::z.2)
  · rintro ⟨a,b⟩ h; exact (q68 hm).mpr (mem_parts.mp h)
  · rintro ⟨a,b⟩ h ⟨c,d⟩ h' e
    have hs := (q0.mp (mem_parts.mp h)).2
    have hnm : m ∉ a++b := by simpa [← hs] using hm
    simp only [List.mem_append, not_or] at hnm
    obtain ⟨rfl,_,rfl⟩ := (List.append_cons_inj_of_notMem hnm.1 hnm.2).mp e
    rfl
  · intro l hl
    have hx : m ∈ l := by
      rw [← List.mem_toFinset, (q0.mp hl).2]; simp
    obtain ⟨a,b,rfl⟩ := List.append_of_mem hx
    exact ⟨(a,b),mem_parts.mpr ((q68 hm).mp hl),rfl⟩
  · intros; rfl

variable [Inhabited α]

def euler (t : R) : Family α R := fun s => ∑ l ∈ words s, t ^ desc l

def q12 (t : R) (flip : Bool) : Family α R := fun s =>
  ∑ l ∈ words s, if ballot l then t ^ (if flip then s.card - desc l else desc l) else 0

lemma q69 (t : R) :
    (q12 t true * q12 t false : Family α R) = q2 t (euler t) := by
  funext s
  change conv _ _ s = _
  rw [q16]
  by_cases hs : s=∅
  · subst s
    have hh : ballot ([] : List α) := by simp [ballot]
    simp only [conv, powerset_empty, sum_singleton, sdiff_self, q12, euler, q82,
      hh, if_true, card_empty, Bool.false_eq_true, if_false, desc, List.length_nil,
      count_zero, pow_zero, zero_tsub, mul_one, add_neg_cancel_right, bot_eq_empty]
  rw [if_neg hs, add_zero]
  let F (a b : List α) := if ballot a.reverse ∧ ballot b then
    t^(a.length - desc a.reverse + desc b) else 0
  calc
    _ = ∑ p ∈ parts s, F p.1 p.2 := by
      rw [q75]
      apply sum_congr rfl
      intro u hu
      change (∑ a ∈ words u, _) * (∑ b ∈ words _, _) = _
      rw [sum_mul]
      rw [← q41 u]
      apply sum_congr rfl; intro a ha
      rw [mul_sum]
      apply sum_congr rfl; intro b hb
      have he := q6 ha
      by_cases h : ballot a.reverse <;> by_cases h' : ballot b <;>
        simp [F,h,h',he,pow_add]
    _ = _ := by
      rw [q93]
      unfold euler
      rw [mul_sum]
      apply sum_congr rfl; intro l hl
      have hn : 0 < l.length := by rw [q6 hl]; exact card_pos.mpr (nonempty_iff_ne_empty.mpr hs)
      rw [show (1+t)*t^desc l = t^desc l+t^(desc l+1) by rw [pow_succ]; ring, ← q97 t l (q0.mp hl).1 hn]
      · apply sum_congr rfl; intro k hk
        have h : k ≤ l.length := by have := mem_range.mp hk; omega
        simp [F,q30,h]


@[simp] lemma desc_nil : desc ([] : List α) = 0 := by simp [desc]
@[simp] lemma desc_single (m : α) : desc [m] = 0 := by simp [desc]
lemma q47 (a b : α) (l : List α) :
    desc (a::b::l) = desc (b::l) + (if b<a then 1 else 0) := by
  simp only [desc, List.length_cons, Nat.add_sub_cancel, count, sum_range_succ', step,
    List.getElem!_cons_succ, List.getElem!_cons_zero]

lemma q56 {m : α} (a b : List α) (hm : ∀ i ∈ a++b, i < m) :
    desc (a++m::b) = desc a + desc b + (if b=[] then 0 else 1) := by
  induction a with
  | nil =>
    cases b with
    | nil => simp
    | cons x b => simp [q47, hm x (by simp)]
  | cons x a ih =>
    cases a with
    | nil =>
      simp only [List.cons_append,List.nil_append, q47]
      have hxm := hm x (by simp)
      simpa [not_lt.mpr hxm.le] using ih (by simp_all)
    | cons y a =>
      simp only [List.cons_append, q47]
      have hr := ih (fun i hi => hm i (by simp at hi ⊢; tauto))
      simp only [List.cons_append] at hr
      omega

/-- Split a word immediately before and after its largest letter. -/
lemma q42 (t : R) {s : Finset α} {m : α} (hm : ∀ x ∈ s, x < m) :
    euler t (insert m s) = (euler t * q3 t (euler t) : Family α R) s := by
  have hnm : m ∉ s := fun h => (hm m h).false
  change ∑ l ∈ words (insert m s), t ^ desc l = conv _ _ s
  rw [q76 hnm, q75 s (fun a b => t ^ desc (a ++ m :: b))]
  apply sum_congr rfl; intro u hu
  rw [tail_val]
  by_cases h : s\u = ∅
  · simp [h,euler]
    apply sum_congr rfl; intro a ha
    have hx : ∀ x ∈ a++[], x < m := by
      intro x h; apply hm; apply mem_powerset.mp hu
      rw [← (q0.mp ha).2]; simpa using h
    simp [q56 a [] hx]
  · rw [if_neg h,add_zero]
    change _ = (∑ a ∈ words u, _) * (t * ∑ b ∈ words (s\u), _)
    rw [sum_mul]; apply sum_congr rfl; intro a ha
    rw [mul_sum, mul_sum]; apply sum_congr rfl; intro b hb
    have hb' : b ≠ [] := by rintro rfl; exact h (q0.mp hb).2.symm
    rw [q56 a b, if_neg hb', pow_succ, pow_add]; ring
    intro x hx
    apply hm
    rcases List.mem_append.mp hx with h₁|h₂
    · apply mem_powerset.mp hu; rw [← (q0.mp ha).2]; simpa
    · apply (sdiff_subset : s\u ⊆ s); rw [← (q0.mp hb).2]; simpa

end OMA.S_arxiv_1810_00993.Proof

namespace OMA.S_arxiv_1810_00993.Proof
open Finset
variable {α : Type*} [LinearOrder α]
variable {R : Type*} [CommRing R]

@[simp] lemma q37 (x y : R) : (scalar (x+y) : Family α R) = scalar x + scalar y := by
  funext u; change (if u=∅ then x+y else 0) = (if u=∅ then x else 0)+(if u=∅ then y else 0)
  split <;> simp_all

@[simp] lemma q38 (x : R) : (scalar (-x) : Family α R) = -scalar x := by
  funext u; change (if u=∅ then -x else 0) = -(if u=∅ then x else 0)
  split <;> simp
@[simp] lemma q39 : (scalar (1:R) : Family α R) = 1 := rfl

lemma q70 (s : Finset α) : clip s (1 : Family α R) = 1 := q21 s 1
lemma q57 (s : Finset α) (m : α) : deriv s m (1 : Family α R) = 0 := q25 s m 1

def signed (f : Family α R) : Family α R := fun s => (-1 : R)^s.card * f s

lemma q58 (f g : Family α R) : signed (f*g) = signed f * signed g := by
  funext s; change (-1:R)^s.card * conv f g s = conv (signed f) (signed g) s
  unfold conv; rw [mul_sum]; apply sum_congr rfl; intro p hp
  have h : s.card = p.card + (s\p).card := by
    rw [card_sdiff_of_subset (mem_powerset.mp hp)]
    have := card_le_card (mem_powerset.mp hp); omega
  rw [h,pow_add]; unfold signed; ring

lemma q88 {β : Type*} (f g : Family β R) : signed (f+g) = signed f + signed g := by
  funext s; exact mul_add _ _ _
lemma q72 (t : R) : signed (scalar t : Family α R) = scalar t := by
  funext u; by_cases h : u=∅ <;> simp [signed,scalar,delta,h]

@[simp] lemma q83 (t : R) (E : Family α R) :
    signed (q3 t E) = q3 t (signed E) := by
  simp [q3,q88,q58,q72]

variable [Inhabited α]

lemma q49 (t : R) {s : Finset α} {m : α} (hm : ∀ x ∈ s, x < m) :
    deriv s m (euler t) = clip s (euler t * q3 t (euler t)) := by
  apply q20; exact fun u hu => q42 t (fun x hx => hm x (hu hx))

lemma q50 (t : R) {s : Finset α} {m : α} (hm : ∀ x ∈ s, x < m) :
    deriv s m (signed (euler t)) = -clip s (signed (euler t) * q3 t (signed (euler t))) := by
  rw [← q24, ← q83, ← q58]
  apply q20; intro u hu
  change (-1:R)^(insert m u).card * euler t (insert m u) = -((-1:R)^u.card * _)
  rw [card_insert_of_notMem (fun h => (hm m (hu h)).false),pow_succ,
    q42 t (fun x hx => hm x (hu hx))]
  ring

/-- If E is the Eulerian family, then signed E times q2 E equals q3 E.
Induct on the alphabet, using the product rule and the split at the largest letter. -/
lemma q65 (t : R) (s : Finset α) :
    clip s (signed (euler t) * q2 t (euler t)) = clip s (q3 t (euler t)) := by
  induction s using induction_on_max with
  | empty =>
    apply q20; intro u hu; have := subset_empty.mp hu; subst u
    change conv _ _ ∅ = _
    simp [conv, signed, q16, tail_val, euler]
  | insert m s hm ih =>
    apply q29 ih
    have hnm : m ∉ s := fun h => (hm m h).false
    simp only [q2, q3, q17, q13, q21, q37, q39,
      q38, sub_eq_add_neg] at ih
    rw [q22 hnm, q50 t hm]
    simp only [q2,q3, q55, q22 hnm, q25,
      zero_mul, zero_add, add_zero, q49 t hm, q17, q13, q21,
      q37, q39, q38, sub_eq_add_neg, q70, q57, q24, q48, neg_zero] at *
    linear_combination (-(clip s (signed (euler t)) * scalar t + (1 - scalar t)) +
      (scalar t * clip s (euler t) + (1 - scalar t))) * ih

/-- Adding the signed family cancels odd-sized tails. The scalar term adjusts the empty tail. -/
def oddKernel (t : R) (E : Family α R) :=
  scalar t * (E + signed E) + scalar (1-t)

lemma q52 (t : R) {s : Finset α} {m : α} (hm : ∀ x ∈ s, x < m) :
    deriv s m (q2 t (euler t)) = clip s (oddKernel t (euler t) * q2 t (euler t)) := by
  have hnm : m ∉ s := fun h => (hm m h).false
  have ih := q65 t s
  unfold q2 q3 at ih
  unfold q2 oddKernel
  simp only [q55, q22 hnm, q25, zero_mul, zero_add, add_zero,
    q49 t hm, q3, q13, q17, q21, sub_eq_add_neg,
    q37, q38, q39, q70, q57, q24, q48, neg_zero] at *
  linear_combination - scalar t * ih

lemma prod_unique (t : R) (P Q : Family α R) (hp : P ∅ = 1) (hq : Q ∅ = 1)
    (C D : α → Family α R)
    (hP : ∀ s m, (∀ x ∈ s, x < m) → deriv s m P = clip s (C m * P))
    (hQ : ∀ s m, (∀ x ∈ s, x < m) → deriv s m Q = clip s (D m * Q))
    (hK : ∀ s m, (∀ x ∈ s, x < m) → clip s (C m + D m) = clip s (oddKernel t (euler t))) :
    P*Q = q2 t (euler t) := by
  suffices H : ∀ s, clip s (P*Q) = clip s (q2 t (euler t)) by
    funext s; simpa only [q54 Subset.rfl] using congrFun (H s) s
  intro s; induction s using induction_on_max with
  | empty =>
    apply q20; intro u hu; obtain rfl := subset_empty.mp hu
    have aux (f g : Finset α → R) : conv f g ∅ = f ∅ * g ∅ := by simp [conv]
    calc
      _ = P ∅ * Q ∅ := aux P Q
      _ = _ := by rw [hp,hq]; simp [q16,euler]
  | insert m s hm ih =>
    apply q29 ih
    rw [q22 (fun h => (hm m h).false), hP s m hm, hQ s m hm, q52 t hm, q13 s (oddKernel t (euler t)) (q2 t (euler t)),
      ← ih, ← hK s m hm]
    simp only [q13, q17]; ring

end OMA.S_arxiv_1810_00993.Proof

namespace OMA.S_arxiv_1810_00993.Proof
open Finset Equiv Equiv.Perm
variable {α : Type*} [LinearOrder α] [Fintype α]
variable {R : Type*} [CommRing R]

def perms (s : Finset α) : Finset (Perm α) := univ.filter fun f => f.support ⊆ s
@[simp] lemma q19 {s : Finset α} {f : Perm α} : f ∈ perms s ↔ f.support ⊆ s := by simp [perms]
@[simp] lemma perms_empty : perms (∅ : Finset α) = {1} := by ext; simp

def tails (s : Finset α) : Finset (List α × Perm α) :=
  s.powerset.biUnion fun u => words u ×ˢ perms (s\u)

lemma mem_tails {s : Finset α} {w : List α} {f : Perm α} :
    (w,f) ∈ tails s ↔ w.Nodup ∧ w.toFinset ⊆ s ∧ f.support ⊆ s\w.toFinset := by
  simp only [tails,mem_biUnion,mem_powerset,mem_product,q0,q19]
  constructor
  · rintro ⟨u,hu,⟨hn,rfl⟩,hf⟩; exact ⟨hn,hu,hf⟩
  · rintro ⟨hn,hu,hf⟩; exact ⟨_,hu,⟨hn,rfl⟩,hf⟩

lemma tail_sum (s : Finset α) (F : List α → Perm α → R) :
    ∑ p ∈ tails s, F p.1 p.2 =
    ∑ u ∈ s.powerset, ∑ a ∈ words u, ∑ b ∈ perms (s\u), F a b := by
  rw [tails, sum_biUnion]; swap
  · intro p hp q hq hpq; apply Finset.disjoint_left.mpr
    rintro ⟨a,b⟩ h h'
    exact hpq ((q0.mp (mem_product.mp h).1).2.symm.trans
        (q0.mp (mem_product.mp h').1).2)
  exact sum_congr rfl fun _ _ => sum_product _ _ _

lemma q26 {m : α} {w : List α} (hn : (m::w).Nodup) (h : w ≠ []) :
    (m::w).formPerm.support = insert m w.toFinset := by
  rw [List.support_formPerm_of_nodup _ hn, List.toFinset_cons]
  rintro x he; injection he with _ he; exact h he

lemma q31 {s : Finset α} {m : α} (hm : m ∉ s) {w : List α} {f : Perm α}
    (h : (w,f) ∈ tails s) :
    (m::w).Nodup ∧ f.Disjoint (m::w).formPerm ∧ f m=m ∧
      (f*(m::w).formPerm).support ⊆ insert m s := by
  obtain ⟨hn,hw,hf⟩ := mem_tails.mp h
  have hnm : m ∉ w := fun hy => hm (hw (List.mem_toFinset.mpr hy))
  have hc : (m::w).Nodup := List.nodup_cons.mpr ⟨hnm,hn⟩
  have hs : (m::w).formPerm.support ⊆ insert m w.toFinset := by
    intro x hx; simpa using List.mem_of_formPerm_apply_ne (mem_support.mp hx)
  have hfm : f m=m := notMem_support.mp (fun h => hm (mem_sdiff.mp (hf h)).1)
  have hd : f.Disjoint (m::w).formPerm := by
    apply disjoint_iff_disjoint_support.mpr; apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases mem_insert.mp (hs hy) with rfl | hi
    · exact (mem_support.mp hx) hfm
    · exact (mem_sdiff.mp (hf hx)).2 hi
  refine ⟨hc,hd,hfm,?_⟩
  rw [hd.support_mul]
  exact union_subset ((hf.trans sdiff_subset).trans (subset_insert _ _)) (hs.trans (insert_subset_insert _ hw))

lemma q59 {m : α} {w : List α} (hn : (m::w).Nodup) :
    (m::w).formPerm.cycleOf m = (m::w).formPerm := by
  cases w with
  | nil => simp only [List.formPerm_singleton]; exact cycleOf_one m
  | cons a w =>
    apply (List.isCycle_formPerm hn (by simp)).cycleOf_eq
    exact mem_support.mp (by rw [q26 hn (by simp)]; simp)

lemma q60 {m : α} {w : List α} (hn : (m::w).Nodup) :
    ((m::w).formPerm.toList m).tail = w := by
  cases w with
  | nil => simp
  | cons a w =>
    have h := toList_formPerm_nontrivial (m::a::w) (by simp) hn
    change (m::a::w).formPerm.toList m = _ at h
    rw [h]; rfl

/-- The cycle through m has a unique linear representation starting at m. A fixed
point corresponds to an empty tail. The residual permutation uses the other letters. -/
lemma q61 {s : Finset α} {m : α} (hm : m ∉ s) (F : Perm α → R) :
    ∑ f ∈ perms (insert m s), F f = ∑ z ∈ tails s, F (z.2 * (m::z.1).formPerm) := by
  symm
  apply sum_bij (fun (z : List α × Perm α) _ => z.2 * (m::z.1).formPerm)
  · rintro ⟨a,f⟩ h; exact q19.mpr (q31 hm h).2.2.2
  · rintro ⟨a,f⟩ ha ⟨b,g⟩ hb e
    obtain ⟨hna,hda,hfa,_⟩ := q31 hm ha
    obtain ⟨hnb,hdb,hgb,_⟩ := q31 hm hb
    have eqc := congrArg (fun p : Perm α => p.cycleOf m) e
    dsimp only at eqc e
    rw [hda.commute.eq,cycleOf_mul_of_apply_right_eq_self hda.symm.commute m hfa,q59 hna,
      hdb.commute.eq,cycleOf_mul_of_apply_right_eq_self hdb.symm.commute m hgb,q59 hnb] at eqc
    have eqw := congrArg (fun p : Perm α => (p.toList m).tail) eqc
    simp only [q60 hna,q60 hnb] at eqw
    subst b
    exact Prod.ext rfl (mul_right_cancel e)
  · intro f hf
    have hf' := q19.mp hf
    by_cases hfm : f m=m
    · refine ⟨([],f),mem_tails.mpr ⟨by simp,by simp,?_⟩,by simp⟩
      simp only [List.toFinset_nil,sdiff_empty]
      intro x hx
      rcases mem_insert.mp (hf' hx) with rfl|h
      · exact False.elim ((mem_support.mp hx) hfm)
      · exact h
    have hm' := mem_support.mpr hfm
    have hpos := length_toList_pos_of_mem_support f m hm'
    obtain ⟨w,hw⟩ : ∃ w, f.toList m = m::w := by
      have hh := f.toList_getElem_zero m hm'
      cases he : f.toList m with
      | nil => simp [he] at hpos
      | cons x w =>
        refine ⟨w,?_⟩
        simp_all
    have hn := f.nodup_toList m
    rw [hw] at hn
    have hwne : w ≠ [] := by rintro rfl; exact f.toList_ne_singleton m m hw
    let c := (m::w).formPerm
    have hc : c = f.cycleOf m := by rw [← formPerm_toList,hw]
    let g := f*c⁻¹
    have hd : g.Disjoint c := disjoint_mul_inv_of_mem_cycleFactorsFinset
      (hc ▸ cycleOf_mem_cycleFactorsFinset_iff.mpr hm')
    have hprod : g*c=f := inv_mul_cancel_right f c
    have hs : c.support = insert m w.toFinset := q26 hn hwne
    have hsub : g.support ∪ c.support ⊆ insert m s := by rwa [← hd.support_mul,hprod]
    have hwsub : w.toFinset ⊆ s := by
      intro x hx
      have h' : x ∈ c.support := hs ▸ mem_insert_of_mem hx
      rcases mem_insert.mp (hsub (mem_union_right _ h')) with rfl | h
      · exact False.elim ((List.nodup_cons.mp hn).1 (List.mem_toFinset.mp hx))
      · exact h
    refine ⟨(w,g),mem_tails.mpr ⟨(List.nodup_cons.mp hn).2,hwsub,?_⟩,hprod⟩
    intro x hx
    have hc' : x ∉ c.support := (Finset.disjoint_left.mp hd.disjoint_support) hx
    rw [hs,mem_insert,not_or] at hc'
    exact mem_sdiff.mpr ⟨(mem_insert.mp (hsub (mem_union_left _ hx))).resolve_left hc'.1,hc'.2⟩
  · intros; rfl

def down (f : Perm α) := (f.support.filter (fun x => f x < x)).card
def up (f : Perm α) := (f.support.filter (fun x => x < f x)).card
def mass (f : Perm α) := ∑ c ∈ f.cycleFactorsFinset, min (up c) (down c)

lemma up_down (f : Perm α) : up f + down f = f.support.card := by
  have h := card_filter_add_card_filter_not (s:=f.support) (fun x => x < f x)
  rw [up,down,← h]; congr 2
  apply filter_congr; intro x hx; have h := mem_support.mp hx
  exact ⟨fun hl => not_lt.mpr hl.le, fun hn => lt_of_le_of_ne (not_lt.mp hn) h⟩

@[simp] lemma mass_one : mass (1 : Perm α) = 0 := by simp [mass]
lemma q77 {f g : Perm α} (h : f.Disjoint g) : mass (f*g) = mass f + mass g := by
  simp [mass,h.cycleFactorsFinset_mul_eq_union,sum_union h.disjoint_cycleFactorsFinset]

lemma q43 {β : Type*} {f g : Perm β} (h : f.Disjoint g) :
    Odd (orderOf (f*g)) ↔ Odd (orderOf f) ∧ Odd (orderOf g) := by
  rw [h.orderOf]
  exact ⟨fun h => ⟨h.of_dvd_nat (Nat.dvd_lcm_left ..), h.of_dvd_nat (Nat.dvd_lcm_right ..)⟩,
    fun ⟨a,b⟩ => (a.mul b).of_dvd_nat (Nat.lcm_dvd_mul ..)⟩

lemma q62 (f : Perm α) : 2*mass f ≤ f.support.card ∧
    (Odd (orderOf f) → f ≠ 1 → 2*mass f < f.support.card) := by
  induction f using cycle_induction_on with
  | base_one => simp
  | base_cycles c hc =>
    simp only [mass,hc.cycleFactorsFinset_eq_singleton,sum_singleton,hc.orderOf]
    have := up_down c
    constructor
    · omega
    · rintro ⟨k,hk⟩ _; omega
  | induction_disjoint c f hd hc ic hf =>
    rw [q77 hd, hd.card_support_mul, q43 hd]
    refine ⟨by omega, fun h _ => ?_⟩
    have h' := ic.2 h.1 hc.ne_one; omega

def q1 (flip : Bool) (k d : ℕ) := if flip then k-d else d

def q4 (t : R) (flip : Bool) : Family α R := fun s =>
  ∑ f ∈ perms s, if Odd f.cycleType.lcm then t ^ q1 flip s.card (mass f) else 0

lemma q8 (t : R) (flip : Bool) (s : Finset α) :
    q4 t flip s = ∑ f ∈ perms s, if Odd (orderOf f) then t ^ q1 flip s.card (mass f) else 0 := by
  simp only [q4,lcm_cycleType]

@[simp] lemma q9 (t : R) (flip : Bool) : q4 t flip (∅ : Finset α) = 1 := by
  simp [q4,q1]

variable [Inhabited α]

lemma q94 {m : α} {w : List α} (hn : (m::w).Nodup) (hw : w ≠ [])
    (hm : ∀ x ∈ w, x < m) :
    down (m::w).formPerm = desc (m::w) := by
  let l := m::w
  have hs : l.formPerm.support = l.toFinset := by simpa only [l,List.toFinset_cons] using q26 hn hw
  change down l.formPerm = desc l
  rw [down,hs,desc,count]
  unfold step
  rw [← card_filter]
  symm
  apply card_bij (fun i _ => l[i]!)
  · intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    have hi' := mem_range.mp hi
    have h₁ : i+1 < l.length := by omega
    have h₀ : i < l.length := by omega
    apply mem_filter.mpr
    rw [q7 l h₀]
    refine ⟨List.mem_toFinset.mpr (List.getElem_mem _),?_⟩
    simp only [List.formPerm_apply_getElem l hn i h₀, Nat.mod_eq_of_lt h₁]
    simpa [q7 l h₀,q7 l h₁] using he
  · intro i hi j hj e
    have h₁ := mem_range.mp (mem_filter.mp hi).1
    have h₂ := mem_range.mp (mem_filter.mp hj).1
    rw [q7 l (show i < l.length by omega),q7 l (show j < l.length by omega)] at e
    exact hn.getElem_inj_iff.mp e
  · intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
    rw [List.formPerm_apply_getElem l hn i hi] at he
    have h₁ : i+1 < l.length := by
      by_contra! hh
      simp only [show i+1=l.length by omega, Nat.mod_self] at he
      have hle : ∀ x ∈ l, x ≤ m := by
        intro x hx; rcases List.mem_cons.mp hx with rfl|h
        · rfl
        · exact (hm x h).le
      exact (hle _ (List.getElem_mem hi)).not_gt he
    simp only [Nat.mod_eq_of_lt h₁] at he
    refine ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,q7 l hi⟩
    simpa [q7 l h₁,q7 l hi] using he

/-- In a nontrivial cycle starting at its maximum, the first edge descends and the
closing edge ascends. This leaves the ordinary comparisons of the tail. -/
def q10 (w : List α) := if w=[] then 0 else min (1 + desc w) (w.length - desc w)
lemma q66 {m : α} {w : List α} (hn : (m::w).Nodup) (hm : ∀ x ∈ w, x < m) :
    mass (m::w).formPerm = q10 w ∧ orderOf (m::w).formPerm = w.length+1 := by
  by_cases h : w=[]
  · subst w; simp [q10]
  have hlen : 2 ≤ (m::w).length := by cases w <;> simp_all
  have hc := List.isCycle_formPerm hn hlen
  have hs := q26 hn h
  have hnm : m ∉ w.toFinset := by simpa using (List.nodup_cons.mp hn).1
  have hcard : (m::w).formPerm.support.card = w.length+1 := by
    rw [hs,card_insert_of_notMem hnm,List.toFinset_card_of_nodup (List.nodup_cons.mp hn).2]
  have hd := q94 hn h hm
  have hmax := q56 ([] : List α) w (m:=m) (by simpa using hm)
  simp [h] at hmax
  have hh := up_down (m::w).formPerm
  simp only [mass,hc.cycleFactorsFinset_eq_singleton,sum_singleton,hc.orderOf,hcard,and_true,
    q10,if_neg h]
  omega

def q11 (t : R) (flip : Bool) : Family α R := fun u =>
  ∑ w ∈ words u, if Even w.length then t^(q1 flip (w.length+1) (q10 w)) else 0

lemma q32 (t : R) (flip : Bool) {s : Finset α} {m : α} (hm : ∀ x ∈ s, x < m) :
    deriv s m (q4 t flip) = clip s (q11 t flip * q4 t flip) := by
  apply q20; intro v hv
  have hnm : m ∉ v := fun h => (hm m (hv h)).false
  change q4 t flip (insert m v) = conv _ _ v
  rw [q8]
  rw [q61 hnm, tail_sum v (fun w f => if Odd (orderOf (f*(m::w).formPerm)) then
    t^q1 flip (insert m v).card (mass (f*(m::w).formPerm)) else 0)]
  apply sum_congr rfl; intro u hu
  have hus := mem_powerset.mp hu
  rw [q8]
  change _ = (∑ w ∈ words u, _) * (∑ f ∈ perms (v\u), _)
  rw [sum_mul]; apply sum_congr rfl; intro w hw
  rw [mul_sum]; apply sum_congr rfl; intro f hf
  obtain ⟨hn,hd,_,_⟩ := q31 hnm (w:=w) (f:=f) (by
    unfold tails; exact mem_biUnion.mpr ⟨_,hu,mem_product.mpr ⟨hw,hf⟩⟩)
  have hlt : ∀ x ∈ w, x < m := fun x hx => hm x (hv (hus
    ((q0.mp hw).2 ▸ List.mem_toFinset.mpr hx)))
  obtain ⟨hma,ho⟩ := q66 hn hlt
  simp only [q77 hd, hma, q43 hd, ho, Nat.odd_add_one]
  by_cases he : Even w.length <;> by_cases hf' : Odd (orderOf f) <;> simp [he,hf']
  rw [← pow_add]
  congr 1
  have h₁ := (q62 f).1
  have h₂ := card_le_card (q19.mp hf)
  have h₃ := q6 hw
  have h₄ := card_le_card hus
  have h₅ : q10 w ≤ w.length + 1 := by
    unfold q10; split <;> omega
  rw [card_insert_of_notMem hnm,card_sdiff_of_subset hus]
  rw [card_sdiff_of_subset hus] at h₂
  cases flip <;> simp [q1] <;> omega

lemma small_pair {β : Type*} [LinearOrder β] [Inhabited β] (t : R) (w : List β) (hn : w.Nodup) (hw : w ≠ []) :
    t^(q1 false (w.length+1) (q10 w)) + t^(q1 true (w.length+1) (q10 w)) =
      t*t^desc w + t*t^desc w.reverse := by
  have hpos : 0<w.length := List.length_pos_iff.mpr hw
  have hr := q46 w hn hpos
  simp only [q1, Bool.false_eq_true, if_false, if_true, q10, if_neg hw]
  rw [← pow_succ', ← pow_succ']
  by_cases h : 1 + desc w ≤ w.length - desc w
  · rw [min_eq_left h, Nat.add_comm 1, show w.length+1-(desc w+1)=desc w.reverse+1 by omega]
  · rw [min_eq_right (by omega), show w.length-desc w = desc w.reverse+1 by omega,
      show w.length+1-(desc w.reverse+1)=desc w+1 by omega, add_comm]

/-- Reversing the tail exchanges the two cyclic counts, so their combined weight
on a nonempty even tail is twice its Eulerian weight times t. -/
lemma q89 {α : Type*} [LinearOrder α] [Inhabited α] (t : R) : (q11 t true + q11 t false : Family α R) =
    oddKernel t (euler t) := by
  funext u
  change (∑ w ∈ words u, _) + (∑ w ∈ words u, _) =
    ((scalar t * (euler t + signed (euler t))) : Family α R) u + _
  rw [q86]
  change _ = t*(euler t u + (-1:R)^u.card * euler t u) + delta (1-t) u
  by_cases h : u=∅
  · subst u; simp [delta,euler,q10,q1]; ring
  rw [delta,if_neg h, add_zero, ← sum_add_distrib]
  by_cases he : Even u.card
  · rw [he.neg_one_pow, one_mul]
    calc
      _ = ∑ w ∈ words u, (t*t^desc w.reverse + t*t^desc w) := by
        apply sum_congr rfl; intro w hw
        have hh : Even w.length := q6 hw ▸ he
        have hne : w ≠ [] := by rintro rfl; exact h (q0.mp hw).2.symm
        simp only [if_pos hh]
        rw [add_comm,small_pair t w (q0.mp hw).1 hne,add_comm]
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, q41 u (fun w => t^desc w)]
        unfold euler; ring
  · have ho := Nat.not_even_iff_odd.mp he
    rw [ho.neg_one_pow, neg_one_mul, add_neg_cancel, mul_zero]
    apply sum_eq_zero; intro w hw; simp [q6 hw, he]

lemma q71 (t : R) :
    (q12 t true * q12 t false : Family α R) = q4 t true * q4 t false := by
  rw [q69]
  symm
  apply prod_unique t _ _ (q9 t true) (q9 t false)
    (fun _ => q11 t true) (fun _ => q11 t false)
  · exact fun _ _ h => q32 t true h
  · exact fun _ _ h => q32 t false h
  · intro s m h; rw [q89]

end OMA.S_arxiv_1810_00993.Proof

namespace OMA.S_arxiv_1810_00993.Proof
open Finset Equiv Equiv.Perm Polynomial
variable {α : Type*} [LinearOrder α] [Inhabited α]

lemma q44 {s : Finset α} (hs : s.Nonempty) {l : List α} (hl : l ∈ words s)
    (hb : ballot l) : 2*desc l < s.card := by
  have len := q6 hl
  have hpos := card_pos.mpr hs
  have hh := hb (l.length-1) (by omega)
  unfold height at hh; unfold desc; omega

lemma q63 {β : Type*} [LinearOrder β] [Fintype β] {s : Finset β} (hs : s.Nonempty) {f : Perm β} (hf : f ∈ perms s)
    (ho : Odd (orderOf f)) : 2*mass f < s.card := by
  by_cases h : f=1
  · subst f; simpa using card_pos.mpr hs
  exact lt_of_lt_of_le ((q62 f).2 ho h) (card_le_card (q19.mp hf))

lemma q27 {β : Type*} (s : Finset β) (p : β → Prop) [DecidablePred p]
    (a : β → ℕ) (d : ℕ) :
    (∑ i ∈ s, if p i then (X : ℤ[X])^a i else 0).coeff d =
      ((s.filter fun i => p i ∧ a i = d).card : ℤ) := by
  rw [finsetSum_coeff,card_filter]
  push_cast
  apply sum_congr rfl; intro i hi
  by_cases h : p i <;> by_cases he : a i=d <;> simp_all [coeff_X_pow, eq_comm]

lemma q33 {β : Type*} (s : Finset β) (p : β → Prop) [DecidablePred p]
    (a : β → ℕ) (d : ℕ) (h : ∀ i ∈ s, p i → a i ≠ d) :
    (∑ i ∈ s, if p i then (X : ℤ[X])^a i else 0).coeff d = 0 := by
  rw [q27]; simp only [Int.natCast_eq_zero, card_eq_zero, filter_eq_empty_iff]
  exact fun i hi ⟨hp,ha⟩ => h i hi hp ha

@[simp] lemma q40 {R : Type*} [CommRing R] (t : R) (flip : Bool) :
    q12 t flip (∅ : Finset α) = 1 := by
  have hh : ballot ([] : List α) := by simp [ballot]
  simp [q12,hh]

lemma q95 {α : Type*} [DecidableEq α] {R : Type*} [CommRing R] {s : Finset α} (hs : s ≠ ∅)
    (a b c d : Finset α → R) (ha : a ∅=1) (hb : b ∅=1) (hc : c ∅=1) (hd : d ∅=1)
    (ih : ∀ p ⊂ s, a p=c p ∧ b p=d p) (h : conv a b s = conv c d s) :
    a s + b s = c s + d s := by
  have e : (∑ p ∈ s.powerset, (a p*b (s\p) - c p*d (s\p))) = 0 := by
    rw [sum_sub_distrib]; exact sub_eq_zero.mpr h
  have hh : (∑ p ∈ s.powerset, (a p*b (s\p) - c p*d (s\p))) =
      ∑ p ∈ s.powerset, ((if p=s then a s-c s else 0)+(if p=∅ then b s-d s else 0)) := by
    apply sum_congr rfl; intro p hp
    by_cases h₁ : p=s
    · subst p; simp [hs,hb,hd]
    by_cases h₂ : p=∅
    · subst p; simp [Ne.symm hs,ha,hc]
    have hp' : p ⊂ s := ssubset_of_subset_of_ne (mem_powerset.mp hp) h₁
    have hsub : s\p ⊂ s := by
      apply ssubset_of_subset_of_ne sdiff_subset; intro eq
      obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr h₂
      have hx' := mem_powerset.mp hp hx
      exact (mem_sdiff.mp (eq ▸ hx')).2 hx
    simp [h₁,h₂,(ih _ hp').1,(ih _ hsub).2]
  rw [hh,sum_add_distrib] at e
  simp at e
  linear_combination e

/-- Proper subset contributions agree by induction. The two end terms give the
ordinary and complementary polynomials, whose degrees lie on opposite sides of half the size. -/
lemma q90 [Fintype α] (s : Finset α) :
    q12 (X : ℤ[X]) true s = q4 X true s ∧
    q12 (X : ℤ[X]) false s = q4 X false s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s=∅
    · subst s; simp
    have hs := nonempty_iff_ne_empty.mpr h
    have he := q95 h (q12 (X : ℤ[X]) true) (q12 X false)
      (q4 X true) (q4 X false) (q40 ..) (q40 ..)
      (q9 ..) (q9 ..) ih (congrFun (q71 (α:=α) X) s)
    have hl : q12 (X : ℤ[X]) false s = q4 X false s := by
      ext d
      by_cases hd : 2*d < s.card
      · have hb : (q12 (X : ℤ[X]) true s).coeff d = 0 := by
          apply q33
          intro l hl hh; have := q44 hs hl hh; simp; omega
        have hp : (q4 (X : ℤ[X]) true s).coeff d = 0 := by
          rw [q8]; apply q33
          intro f hf hh; have := q63 hs hf hh; simp [q1]; omega
        simpa only [coeff_add,hb,hp,zero_add] using congrArg (fun p : ℤ[X] => p.coeff d) he
      · trans 0
        · apply q33; intro l hl hh; have := q44 hs hl hh; simp; omega
        · symm; rw [q8]; apply q33
          intro f hf hh; have := q63 hs hf hh; simp [q1]; omega
    exact ⟨add_right_cancel (hl ▸ he),hl⟩

open OMA.S_arxiv_1810_00993

def letters {n : ℕ} (f : Perm (Fin n)) := List.ofFn fun i => f i

lemma q51 {n : ℕ} [NeZero n] (f : Perm (Fin n)) : letters f ∈ words univ := by
  rw [q0]
  exact ⟨List.nodup_ofFn.mpr f.injective, Finset.eq_univ_of_forall fun x =>
    List.mem_toFinset.mpr (List.mem_ofFn.mpr (f.surjective x))⟩

lemma q78 {n : ℕ} [NeZero n] {l : List (Fin n)} (hl : l ∈ words univ) :
    ∃ f : Perm (Fin n), letters f = l := by
  have hlen : l.length = n := by simpa using q6 hl
  let f (i : Fin n) := l[i.val]'(by rw [hlen]; exact i.isLt)
  have hf : Function.Injective f := by
    intro i j h; exact Fin.ext ((q0.mp hl).1.getElem_inj_iff.mp h)
  let p := Equiv.ofBijective f ⟨hf,Finite.surjective_of_injective hf⟩
  refine ⟨p,List.ext_getElem (by simp [letters,hlen]) ?_⟩
  intro i h₁ h₂
  simp only [letters,List.getElem_ofFn]; rfl

lemma q23 {n : ℕ} [NeZero n] (f : Perm (Fin n)) {k : ℕ} (hk : k < n) :
    count (letters f) k = descCount f k := by
  unfold count descCount
  rw [card_filter]
  apply sum_congr rfl; intro j hj
  have h₁ : j+1<n := by have := mem_range.mp hj; omega
  have h₀ : j<n := by omega
  have h₁' : j+1 < (letters f).length := by simpa [letters]
  have h₀' : j < (letters f).length := by simpa [letters]
  unfold step
  rw [q7 (letters f) h₁', q7 (letters f) h₀']
  simp only [letters,List.getElem_ofFn, word,
    dif_pos h₁, dif_pos h₀, Fin.lt_def]

lemma q34 {n : ℕ} (f : Perm (Fin n)) {k : ℕ} (hk : k < n) :
    ascCount f k + descCount f k = k := by
  unfold ascCount descCount
  have h := card_filter_add_card_filter_not (s:=range k) (fun i => word f i < word f (i+1))
  apply Eq.trans _ (h.trans (card_range k))
  congr 2
  apply filter_congr; intro i hi
  have h₁ : i+1<n := by have := mem_range.mp hi; omega
  have h₀ : i<n := by omega
  have hne : word f (i+1) ≠ word f i := by
    simp only [word,dif_pos h₁,dif_pos h₀]
    intro eq
    have e := f.injective (Fin.ext eq)
    have e' := congrArg Fin.val e
    dsimp only at e'
    omega
  exact ⟨fun h => not_lt.mpr h.le, fun h => lt_of_le_of_ne (not_lt.mp h) hne⟩

lemma q35 {n : ℕ} [NeZero n] (f : Perm (Fin n)) :
    ballot (letters f) ↔ IsBallot f := by
  simp only [ballot,letters,List.length_ofFn,IsBallot]
  constructor
  · intro h k hk
    have hh : 0 ≤ height (letters f) k := h k (by omega)
    have ha := q34 f (k:=k) (by omega)
    rw [height,q23 _ (by omega)] at hh
    omega
  · intro h k hk
    change 0 ≤ height (letters f) k
    rw [height,q23 _ hk]
    have ha := q34 f hk
    have hh := h k (by omega)
    omega

lemma q45 {n : ℕ} [NeZero n] (f : Perm (Fin n)) : desc (letters f) = des f := by
  have len : (letters f).length = n := List.length_ofFn
  rw [desc,len,des,q23]
  have := NeZero.pos n; omega

lemma q96 {n : ℕ} [NeZero n] (d : ℕ) :
    Set.ncard {π : Perm (Fin n) | IsBallot π ∧ des π = d} =
    ((words (univ : Finset (Fin n))).filter fun l => ballot l ∧ desc l=d).card := by
  classical
  let s := univ.filter fun π : Perm (Fin n) => IsBallot π ∧ des π = d
  have heq : {π : Perm (Fin n) | IsBallot π ∧ des π=d} = (s : Set _) := by ext; simp [s]
  rw [heq,Set.ncard_coe_finset]
  apply card_bij (fun f _ => letters f)
  · intro f hf; simpa [s,q51,q35,q45] using hf
  · intro f hf g hg e; exact Equiv.ext (congrFun (List.ofFn_injective e))
  · intro l hl
    obtain ⟨f,rfl⟩ := q78 (mem_filter.mp hl).1
    refine ⟨f,?_,rfl⟩
    simpa [s,q51,q35,q45] using hl

lemma main_positive {n : ℕ} [NeZero n] (d : ℕ) :
    Set.ncard {π : Perm (Fin n) | IsBallot π ∧ des π = d} =
    Set.ncard {π : Perm (Fin n) | Odd (orderOf π) ∧ M π = d} := by
  classical
  let s : Finset (Fin n) := univ
  have eq := congrArg (fun p : ℤ[X] => p.coeff d) (q90 s).2
  rw [q8] at eq
  change (∑ l ∈ words s, if ballot l then (X : ℤ[X])^desc l else 0).coeff d =
    (∑ f ∈ perms s, if Odd (orderOf f) then (X : ℤ[X])^mass f else 0).coeff d at eq
  rw [q27,q27] at eq
  have he : {π : Perm (Fin n) | Odd (orderOf π) ∧ M π = d} =
      (↑((perms s).filter fun f => Odd (orderOf f) ∧ mass f=d) : Set _) := by
    ext x
    change Odd (orderOf x) ∧ mass x = d ↔ x ∈ (perms s).filter _
    exact ⟨fun h => mem_filter.mpr ⟨q19.mpr (subset_univ _),h⟩,fun h => (mem_filter.mp h).2⟩
  rw [q96,he,Set.ncard_coe_finset]
  exact_mod_cast eq

end OMA.S_arxiv_1810_00993.Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_00993.main := by
  intro n d
  cases n with
  | zero =>
    congr 1; ext f
    obtain rfl : f = 1 := Subsingleton.elim ..
    simp [OMA.S_arxiv_1810_00993.IsBallot,OMA.S_arxiv_1810_00993.des,
      OMA.S_arxiv_1810_00993.descCount,OMA.S_arxiv_1810_00993.M]
  | succ n => exact OMA.S_arxiv_1810_00993.Proof.main_positive d
