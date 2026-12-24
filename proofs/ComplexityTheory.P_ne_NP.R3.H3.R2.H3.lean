import OMAReductions.R_ComplexityTheory_P_ne_NP_R3_H3_R2
import Mathlib

-- Credit: @pankajarm. Circuit construction for @zxcipo753's seed tree, PR #288379.
-- A set of available Boolean functions records which wires can be reused without copying gates.

open Filter
namespace SeedTree
abbrev Gate := (Bool → Bool → Bool) × ℕ × ℕ
abbrev Circ := List Gate × ℕ
def bit (x : List Bool) (i : ℕ) := x[i]?.getD false
def step (x : List Bool) (g : Gate) := x ++ [g.1 (bit x g.2.1) (bit x g.2.2)]
def valid (k : ℕ) (l : List Gate) :=
  ∀ i (hi : i < l.length), l[i].2.1 < k+i ∧ l[i].2.2 < k+i
def ok (k : ℕ) (c : Circ) := c.2 < k + c.1.length ∧ valid k c.1
def run (c : Circ) (x : List Bool) := bit (c.1.foldl step x) c.2

variable {α : Type}
def wires (k : ℕ) (x : α → List Bool) : Set (α → Bool) :=
  {f | ∃ i, i < k ∧ ∀ a, bit (x a) i = f a}
def Build (P Q : Set (α → Bool)) (b : ℕ) : Prop :=
  ∀ (k : ℕ) (x : α → List Bool), (∀ a, (x a).length = k) → P ⊆ wires k x →
    ∃ l : List Gate, valid k l ∧ l.length ≤ b ∧
      Q ⊆ wires (k + l.length) (fun a => l.foldl step (x a))
variable {P Q R : Set (α → Bool)} {b c : ℕ}

theorem wires_append {x y : α → List Bool} {k l : ℕ} (hx : ∀ a, (x a).length = k) :
    wires (k+l) (fun a => x a ++ y a) = wires k x ∪ wires l y := by
  ext f
  constructor
  · rintro ⟨i, hi, e⟩
    by_cases h : i < k
    · left
      refine ⟨i, h, fun a => ?_⟩
      simpa only [bit, List.getElem?_append_left (show i < (x a).length by rw [hx]; exact h)] using e a
    · right
      refine ⟨i-k, by omega, fun a => ?_⟩
      simpa only [bit, List.getElem?_append_right (show (x a).length ≤ i by rw [hx]; omega), hx] using e a
  · rintro (⟨i, hi, e⟩ | ⟨i, hi, e⟩)
    · refine ⟨i, by omega, fun a => ?_⟩
      simpa only [bit, List.getElem?_append_left (show i < (x a).length by rw [hx]; exact hi)] using e a
    · refine ⟨k+i, by omega, fun a => ?_⟩
      simpa only [bit, List.getElem?_append_right (show (x a).length ≤ k+i by rw [hx]; omega),
        hx, Nat.add_sub_cancel_left] using e a

theorem more (l : List Gate) (w : List Bool) :
    ∃ v, l.foldl step w = w ++ v ∧ v.length = l.length := by
  induction l generalizing w with
  | nil => exact ⟨[], by simp⟩
  | cons g gs ih =>
    obtain ⟨v,h,e⟩ := ih (step w g)
    refine ⟨g.1 (bit w g.2.1) (bit w g.2.2) :: v, ?_, by simp [e]⟩
    rw [List.foldl_cons, h]
    simp [step]

theorem valid_append {k : ℕ} {s t : List Gate} (h : valid k s)
    (g : valid (k+s.length) t) : valid k (s ++ t) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases h' : i < s.length
  · simpa only [List.getElem_append_left h'] using h i h'
  · have e := g (i-s.length) (by omega)
    rw [List.getElem_append_right (by omega : s.length ≤ i)]
    rwa [show k+s.length+(i-s.length) = k+i by omega] at e

theorem Build.mono (h : Build P Q b) {S : Set (α → Bool)} (l : P ⊆ S) (r : R ⊆ Q)
    (e : b ≤ c) : Build S R c := by
  intro k x hx hp
  obtain ⟨t, ht, htc, hq⟩ := h k x hx (l.trans hp)
  exact ⟨t, ht, htc.trans e, r.trans hq⟩

theorem Build.zero (h : Q ⊆ P) : Build P Q 0 := by
  intro k x hx hp
  exact ⟨[], by simp [valid], le_rfl, h.trans hp⟩

theorem Build.thenDo (h : Build P Q b) (g : Build (P ∪ Q) R c) :
    Build P (P ∪ Q ∪ R) (b+c) := by
  intro k x hx hp
  obtain ⟨s, hs, es, hq⟩ := h k x hx hp
  have lift (m : ℕ) (w : α → List Bool) (hw : ∀ a, (w a).length = m) (l : List Gate) :
      wires m w ⊆ wires (m+l.length) (fun a => l.foldl step (w a)) ∧
      ∀ a, (l.foldl step (w a)).length = m + l.length := by
    constructor
    · rintro f ⟨i, hi, he⟩
      refine ⟨i, by omega, fun a => ?_⟩
      obtain ⟨v, hv, _⟩ := more l (w a)
      change bit (l.foldl step (w a)) i = f a
      rw [hv]
      simpa only [bit, List.getElem?_append_left (show i < (w a).length by rw [hw]; exact hi)] using he a
    · intro a
      obtain ⟨v, hv, ev⟩ := more l (w a)
      rw [hv, List.length_append, hw, ev]
  obtain ⟨a, d⟩ := lift k x hx s
  have pq := Set.union_subset (hp.trans a) hq
  obtain ⟨t, ht, et, hr⟩ := g _ _ d pq
  refine ⟨s ++ t, valid_append hs ht, by rw [List.length_append]; omega, ?_⟩
  simp only [List.length_append, List.foldl_append, ← Nat.add_assoc]
  exact Set.union_subset (pq.trans (lift _ _ d t).1) hr

theorem Build.trans (h : Build P Q b) (g : Build Q R c) : Build P R (b+c) :=
  (h.thenDo (g.mono Set.subset_union_right (Set.Subset.refl _) le_rfl)).mono
    (Set.Subset.refl _) Set.subset_union_right le_rfl

theorem Build.both (h : Build P Q b) (g : Build P R c) : Build P (Q ∪ R) (b+c) :=
  (h.thenDo (g.mono Set.subset_union_left (Set.Subset.refl _) le_rfl)).mono
    (Set.Subset.refl _) (Set.union_subset_union Set.subset_union_right (Set.Subset.refl _)) le_rfl

theorem Build.ofGate {f g : α → Bool} (op : Bool → Bool → Bool) (hf : f ∈ P) (hg : g ∈ P) :
    Build P {fun a => op (f a) (g a)} 1 := by
  intro k x hx hp
  obtain ⟨i, hi, ei⟩ := hp hf
  obtain ⟨j, hj, ej⟩ := hp hg
  refine ⟨[(op, i, j)], ?_, le_rfl, Set.singleton_subset_iff.mpr ⟨k, by simp, fun a => ?_⟩⟩
  · intro t ht
    simp at ht
    subst t
    exact ⟨hi,hj⟩
  · simp only [List.foldl_cons, List.foldl_nil, step, ei, ej]
    simp [bit, hx]

theorem Build.const (hp : P.Nonempty) (v : Bool) : Build P {fun _ => v} 1 := by
  obtain ⟨_, hf⟩ := hp
  exact Build.ofGate (fun _ _ => v) hf hf

theorem Build.byBits {k : ℕ} {x : α → List Bool}
    (h : ∀ i : Fin k, Build P {fun a => bit (x a) i.val} b) : Build P (wires k x) (k*b) := by
  induction k with
  | zero =>
    rw [zero_mul]
    exact Build.zero (by rintro _ ⟨i,hi,_⟩; omega)
  | succ k ih =>
    rw [Nat.succ_mul]
    apply ((ih (fun i => h i.castSucc)).both (h (Fin.last k))).mono (Set.Subset.refl _) _ le_rfl
    rintro f ⟨i,hi,e⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h'|rfl
    · exact Or.inl ⟨i,h',e⟩
    · right
      exact (funext e).symm

theorem Build.finish {k : ℕ} {x : α → List Bool} (hx : ∀ a, (x a).length = k)
    {f : α → Bool} (h : Build (wires k x) {f} b) :
    ∃ d, ok k d ∧ d.1.length ≤ b ∧ ∀ a, run d (x a) = f a := by
  obtain ⟨l, hl, e, hq⟩ := h k x hx (Set.Subset.refl _)
  obtain ⟨i,hi,e'⟩ := hq (Set.mem_singleton f)
  exact ⟨(l,i), ⟨hi,hl⟩, e, e'⟩

-- Simulate each gate on the available wires, retaining its output for the remaining gates.
theorem Build.sim {k : ℕ} {x : α → List Bool} (hx : ∀ a, (x a).length = k)
    {d : Circ} (hd : ok k d) (hp : wires k x ⊆ P) :
    Build P {fun a => run d (x a)} d.1.length := by
  rcases d with ⟨l, out⟩
  induction l generalizing k x P with
  | nil =>
    apply Build.zero
    apply Set.singleton_subset_iff.mpr
    exact hp ⟨out, hd.1, fun _ => rfl⟩
  | cons g l ih =>
    have hg : g.2.1 < k ∧ g.2.2 < k := hd.2 0 (by simp)
    let v := fun a => g.1 (bit (x a) g.2.1) (bit (x a) g.2.2)
    have gate : Build P {v} 1 :=
      Build.ofGate (f := fun a => bit (x a) g.2.1) (g := fun a => bit (x a) g.2.2)
        g.1 (hp ⟨g.2.1, hg.1, fun _ => rfl⟩) (hp ⟨g.2.2, hg.2, fun _ => rfl⟩)
    let y := fun a => x a ++ [v a]
    have hy : ∀ a, (y a).length = k + 1 := by simp [y, hx]
    have hpy : wires (k + 1) y ⊆ P ∪ {v} := by
      unfold y
      rw [wires_append (l := 1) (y := fun a => [v a]) hx]
      apply Set.union_subset_union hp
      rintro f ⟨i, hi, hf⟩
      have hi0 : i = 0 := by omega
      subst i
      exact Set.mem_singleton_iff.mpr (funext fun a => (hf a).symm)
    have ht : ok (k + 1) (l, out) := by
      constructor
      · have ho : out < k + (l.length + 1) := hd.1
        change out < k + 1 + l.length
        omega
      · intro i hi
        have hi' : i < l.length := hi
        have h := hd.2 (i + 1) (by simpa using hi')
        change l[i].2.1 < k + (i + 1) ∧ l[i].2.2 < k + (i + 1) at h
        change l[i].2.1 < k + 1 + i ∧ l[i].2.2 < k + 1 + i
        rwa [Nat.add_assoc, Nat.add_comm 1 i]
    have rest := ih (k := k + 1) (x := y) (P := P ∪ {v}) hy hpy ht
    change Build P {fun a => run (l, out) (y a)} (l.length + 1)
    exact (gate.thenDo rest).mono (Set.Subset.refl P) Set.subset_union_right
      (by change 1 + l.length ≤ l.length + 1; omega)

def addr (x : List Bool) := x.foldl (fun a b => 2*a + cond b 1 0) 0
def tree {S : Type} (out : S → Bool) (G : S → S × S) :=
  Nat.rec (motive := fun _ => S → List Bool) (fun s => [out s])
    (fun _ t s => t (G s).1 ++ t (G s).2)
theorem tree_len {S : Type} (out : S → Bool) (G : S → S × S) (n : ℕ) (s : S) :
    (tree out G n s).length = 2^n := by
  induction n generalizing s with
  | zero => simp [tree]
  | succ n ih =>
    change (tree out G n (G s).1 ++ tree out G n (G s).2).length = _
    rw [List.length_append, ih, ih, pow_succ, mul_two]
-- A fixed polynomial cost is eventually smaller than the binary table.
private lemma poly_le_table (C k : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, C * n ^ k ≤ 2 ^ n := by
  have h := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k
    (by norm_num : (1 : ℝ) < 2)
  have h' := (h.const_mul_left (C : ℝ)).bound (by norm_num : (0 : ℝ) < 1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp h'
  refine ⟨N, fun n hn => ?_⟩
  have hb : ‖(C : ℝ) * (n : ℝ) ^ k‖ ≤ 1 * ‖(2 : ℝ) ^ n‖ := hN n hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul] at hb
  exact_mod_cast hb

theorem h3_bound :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ d L : ℕ, 2 ^ (d+1) ≤ 2 ^ n → L ^ 10 ≤ 2 ^ (11*n) →
      2 + 2 ^ (d+1) * (2 * (n ^ 2 + 1) * n ^ 8) + L ≤ 2 ^ (3*n) := by
  obtain ⟨N, hN⟩ := poly_le_table 4 10
  refine ⟨max N 2, ?_⟩
  intro n hn d L hd hL
  have hn' : 2 ≤ n := by omega
  have hw : 2 * (n ^ 2 + 1) * n ^ 8 ≤ 2 ^ n := by
    refine le_trans ?_ (hN n (by omega))
    have h8 : n ^ 8 ≤ n ^ 10 := Nat.pow_le_pow_right (by omega) (by decide)
    linarith only [h8]
  have htree : 2 ^ (d+1) * (2 * (n ^ 2 + 1) * n ^ 8) ≤ 2 ^ (2*n) := by
    rw [two_mul n, pow_add 2 n n]
    exact Nat.mul_le_mul hd hw
  have htest : L ≤ 2 ^ (2*n) := by
    apply (Nat.pow_le_pow_iff_left (by decide : (10 : ℕ) ≠ 0)).mp
    rw [← pow_mul]
    exact hL.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hpos : 0 < 2 ^ (2*n) := by positivity
  calc
    _ ≤ 4 * 2 ^ (2*n) := by omega
    _ = 2 ^ (2 + 2*n) := by rw [pow_add]; rfl
    _ ≤ 2 ^ (3*n) := Nat.pow_le_pow_right (by decide) (by omega)

abbrev Seed (n : ℕ) := Bool × (Fin (n^2) → Bool)
variable {n : ℕ}
def enc (s : Seed n) := s.1 :: List.ofFn s.2
def pair (p : Seed n × Seed n) := enc p.1 ++ enc p.2
theorem elen (s : Seed n) : (enc s).length = n^2+1 := by simp [enc]
theorem plen (p : Seed n × Seed n) : (pair p).length = 2*(n^2+1) := by
  rw [pair, List.length_append, elen, elen, two_mul]
def Cheap (G : Seed n → Seed n × Seed n) : Prop :=
  ∀ i : Fin (2*(n^2+1)), ∃ d, ok (n^2+1) d ∧ d.1.length ≤ n^8 ∧
    ∀ s, run d (enc s) = bit (pair (G s)) i.val
def bits (s : α → Seed n) := wires (n^2+1) (fun a => enc (s a))

theorem expand {G : Seed n → Seed n × Seed n} (hc : Cheap G) (s : α → Seed n) :
    Build (bits s) (bits (fun a => (G (s a)).1) ∪ bits (fun a => (G (s a)).2))
      (2*(n^2+1)*n^8) := by
  have h : Build (bits s) (wires (2*(n^2+1)) (fun a => pair (G (s a))))
      (2*(n^2+1)*n^8) := by
    apply Build.byBits
    intro i
    obtain ⟨d,hd,hl,he⟩ := hc i
    have hb := Build.sim (x := fun a => enc (s a)) (fun a => elen (s a)) hd
      (Set.Subset.refl (bits s))
    simp only [he] at hb
    exact hb.mono (Set.Subset.refl _) (Set.Subset.refl _) hl
  unfold bits
  rw [← wires_append (fun a => elen (G (s a)).1), ← two_mul]
  exact h

def constants (α : Type) : Set (α → Bool) := {fun _ => false} ∪ ({fun _ => true} : Set (α → Bool))
theorem constant_mem (v : Bool) : (fun _ : α => v) ∈ constants α := by
  cases v <;> simp [constants]
theorem add_constants (hp : P.Nonempty) : Build P (P ∪ constants α) 2 := by
  have h := (Build.const hp false).both (Build.const hp true)
  exact ((Build.zero (Set.Subset.refl P)).both h)

-- Independent computations can share a circuit with both sets of inputs available.
private theorem parallel_build {U : Set (α → Bool)}
    (h : Build P Q b) (g : Build R U c) : Build (P ∪ R) (Q ∪ U) (b + c) :=
  (h.mono Set.subset_union_left (Set.Subset.refl _) le_rfl).both
    (g.mono Set.subset_union_right (Set.Subset.refl _) le_rfl)

-- Each internal vertex needs one doubling. A leaf already has its output bit.
private theorem expand_tree {G : Seed n → Seed n × Seed n} (hc : Cheap G)
    (d : ℕ) (s : α → Seed n) :
    Build (bits s) (wires (2^d) (fun a => tree Prod.fst G d (s a)))
      ((2^d-1) * (2*(n^2+1)*n^8)) := by
  induction d generalizing s with
  | zero =>
    rw [pow_zero, Nat.sub_self, zero_mul]
    apply Build.zero
    rintro f ⟨i,hi,he⟩
    have h0 : i = 0 := by omega
    subst i
    exact ⟨0, Nat.zero_lt_succ _, he⟩
  | succ d ih =>
    have sub := parallel_build (ih (fun a => (G (s a)).1)) (ih (fun a => (G (s a)).2))
    have h := (expand hc s).trans sub
    have cost : (2:ℕ)^(d+1) - 1 = 1 + ((2^d - 1) + (2^d - 1)) := by
      have hpos : 0 < (2:ℕ)^d := by positivity
      rw [pow_succ, mul_two]
      omega
    rw [cost, add_mul, one_mul, add_mul]
    change Build (bits s)
      (wires (2^(d+1)) (fun a => tree Prod.fst G d (G (s a)).1 ++
        tree Prod.fst G d (G (s a)).2)) _
    rw [pow_succ, mul_two, wires_append (fun a => tree_len Prod.fst G d (G (s a)).1)]
    exact h

private theorem fixed_wires (l : List Bool) :
    wires l.length (fun _ : α => l) ⊆ constants α := by
  rintro f ⟨i, _, he⟩
  rw [← funext he]
  exact constant_mem (bit l i)

private theorem compile_test {G : Seed n → Seed n × Seed n} (hc : Cheap G)
    (test : Circ) (ht : ok (2^n) test) (d : ℕ) (l r : List Bool)
    (size : l.length + 2^(d+1) + r.length = 2^n)
    (cost : 2 + 2^(d+1) * (2*(n^2+1)*n^8) + test.1.length ≤ 2^(3*n)) :
    ∃ z : Circ, ok (2*(n^2+1)) z ∧ z.1.length ≤ 2^(3*n) ∧
      ∀ x y, run z (pair (x,y)) =
        run test (l ++ (tree Prod.fst G d x ++ tree Prod.fst G d y) ++ r) := by
  let A := Seed n × Seed n
  let X := fun p : A => tree Prod.fst G d p.1
  let Y := fun p : A => tree Prod.fst G d p.2
  let mid := fun p : A => X p ++ Y p
  let input := fun p : A => l ++ (mid p ++ r)
  let W := wires (2*(n^2+1)) (pair (n := n))
  have lenmid : ∀ p, (mid p).length = 2^(d+1) := by
    intro p
    rw [show mid p = X p ++ Y p by rfl, List.length_append, pow_succ, mul_two]
    exact congrArg₂ Nat.add (tree_len Prod.fst G d p.1) (tree_len Prod.fst G d p.2)
  have leninput : ∀ p, (input p).length = 2^n := by
    intro p
    simp only [input, List.length_append, lenmid, ← Nat.add_assoc]
    exact size
  have trees : Build W (wires (2^(d+1)) mid) (2^(d+1) * (2*(n^2+1)*n^8)) := by
    have both := parallel_build (expand_tree hc d (Prod.fst : A → Seed n))
      (expand_tree hc d (Prod.snd : A → Seed n))
    have ew : W = bits (Prod.fst : A → Seed n) ∪ bits (Prod.snd : A → Seed n) := by
      unfold bits
      rw [← wires_append (fun p : A => elen p.1), ← two_mul]
      rfl
    rw [ew, pow_succ, mul_two, add_mul]
    unfold mid
    rw [wires_append (x := X) (y := Y) (fun p => tree_len Prod.fst G d p.1)]
    exact both.mono (Set.Subset.refl _) (Set.Subset.refl _)
      (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
        (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
  have hp : W.Nonempty :=
    ⟨fun p => bit (pair p) 0, 0, by positivity, fun _ => rfl⟩
  have consts : Build W (constants A) 2 :=
    (add_constants hp).mono (Set.Subset.refl _) Set.subset_union_right le_rfl
  have cover : wires (2^n) input ⊆ constants A ∪ wires (2^(d+1)) mid := by
    unfold input
    rw [← size, Nat.add_assoc, wires_append (x := fun _ : A => l) (fun _ => rfl),
      wires_append lenmid]
    exact Set.union_subset ((fixed_wires l).trans Set.subset_union_left)
      (Set.union_subset Set.subset_union_right ((fixed_wires r).trans Set.subset_union_left))
  have compiled := (consts.both trees).trans (Build.sim leninput ht cover)
  obtain ⟨z, hz, hlen, he⟩ := Build.finish (x := pair) (fun p => plen p) compiled
  refine ⟨z, hz, hlen.trans cost, ?_⟩
  intro x y
  rw [List.append_assoc]
  exact he (x,y)

end SeedTree
open SeedTree

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R3_H3_R2.H3 := by
  obtain ⟨N, hN⟩ := h3_bound
  refine ⟨N, ?_⟩
  intro n hn
  change ∀ G : Seed n → Seed n × Seed n, Cheap G → ∀ test : Circ,
    ok (2^n) test → test.1.length^10 ≤ 2^(11*n) →
    ∀ (d : ℕ) (l r : List Bool), l.length + 2^(d+1) + r.length = 2^n →
      ∃ z : Circ, ok (2*(n^2+1)) z ∧ z.1.length ≤ 2^(3*n) ∧
        ∀ x y, run z (pair (x,y)) =
          run test (l ++ (tree Prod.fst G d x ++ tree Prod.fst G d y) ++ r)
  intro G hc test ht hcost d l r size
  exact compile_test (G := G) hc test ht d l r size
    (hN n hn d test.1.length (by omega) hcost)
