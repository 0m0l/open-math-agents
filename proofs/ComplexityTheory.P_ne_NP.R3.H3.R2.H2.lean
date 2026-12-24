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

def walk {S : Type} (G : S → S × S) : List Bool → S → S
  | [], s => s
  | b :: bs, s => walk G bs (if b then (G s).2 else (G s).1)

private theorem addr_shift (x : List Bool) (a : ℕ) :
    x.foldl (fun n b => 2*n + cond b 1 0) a = 2^x.length * a + addr x := by
  induction x generalizing a with
  | nil => simp [addr]
  | cons b bs ih =>
    simp only [addr, List.foldl_cons, List.length_cons]
    rw [ih (2*a + cond b 1 0), ih (2*0 + cond b 1 0), pow_succ]
    ring

private theorem addr_right (x : List Bool) :
    addr (true :: x) = 2^x.length + addr x := by
  change x.foldl (fun n b => 2*n + cond b 1 0) 1 = _
  rw [addr_shift, mul_one]

private theorem addr_bound (x : List Bool) : addr x < 2^x.length := by
  induction x with
  | nil => exact Nat.zero_lt_one
  | cons b bs ih =>
    rw [List.length_cons, pow_succ]
    cases b with
    | false =>
      change addr bs < 2^bs.length * 2
      omega
    | true =>
      rw [addr_right]
      omega

theorem tree_bit {S : Type} (out : S → Bool) (G : S → S × S) (x : List Bool) (s : S) :
    bit (tree out G x.length s) (addr x) = out (walk G x s) := by
  induction x generalizing s with
  | nil => rfl
  | cons b bs ih =>
    change bit (tree out G bs.length (G s).1 ++ tree out G bs.length (G s).2)
      (addr (b :: bs)) = out (walk G bs (if b then (G s).2 else (G s).1))
    cases b with
    | false =>
      have h : addr (false :: bs) < (tree out G bs.length (G s).1).length := by
        rw [tree_len]
        exact addr_bound bs
      unfold bit
      rw [List.getElem?_append_left h]
      exact ih (G s).1
    | true =>
      rw [addr_right]
      have h : (tree out G bs.length (G s).1).length ≤ 2^bs.length + addr bs := by
        rw [tree_len]
        omega
      unfold bit
      rw [List.getElem?_append_right h, tree_len, Nat.add_sub_cancel_left]
      exact ih (G s).2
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

theorem h2_bound (q : ℕ) (hq : 2 ≤ q) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀,
      let n := q * m
      1 ≤ n ∧ 2 + n * (2 * (n ^ 2 + 1) * n ^ 8 + (n ^ 2 + 1) * 3) ≤ 2 ^ m / (10 * n) := by
  obtain ⟨N, hN⟩ := poly_le_table (120 * q ^ 12) 12
  refine ⟨max N 1, ?_⟩
  intro m hm
  let n := q * m
  have hn : 1 ≤ n := Nat.mul_pos (by omega : 0 < q) (by omega : 0 < m)
  refine ⟨hn, (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0 < 10) hn)).mpr ?_⟩
  calc
    (2 + n * (2 * (n ^ 2 + 1) * n ^ 8 + (n ^ 2 + 1) * 3)) * (10 * n)
        ≤ 120 * n ^ 12 := by
          have hpow (i : ℕ) (hi : i ≤ 12) : n ^ i ≤ n ^ 12 := Nat.pow_le_pow_right hn hi
          linarith only [hpow 1 (by decide), hpow 2 (by decide), hpow 4 (by decide),
            hpow 10 (by decide)]
    _ = (120 * q ^ 12) * m ^ 12 := by rw [show n = q * m from rfl, mul_pow, mul_assoc]
    _ ≤ 2 ^ m := hN m (by omega)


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

-- A selector is two masks and an OR. This lets each address bit choose a whole seed.
theorem choose_gate {x y z : α → Bool} (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P) :
    Build P {fun a => if x a then z a else y a} 3 := by
  let l := fun a => !(x a) && y a
  let r := fun a => x a && z a
  have hl : Build P {l} 1 := Build.ofGate (fun u v => !u && v) hx hy
  have hr : Build P {r} 1 := Build.ofGate (fun u v => u && v) hx hz
  have hs : (fun a => if x a then z a else y a) = (fun a => l a || r a) := by
    funext a
    unfold l r
    cases x a <;> simp
  rw [hs]
  exact (hl.both hr).trans (Build.ofGate (· || ·) (f := l) (g := r)
    (Or.inl rfl) (Or.inr rfl))

theorem next_seed {G : Seed n → Seed n × Seed n} (hc : Cheap G)
    {s : α → Seed n} (hs : bits s ⊆ P) {x : α → Bool} (hx : x ∈ P) :
    Build P (bits (fun a => if x a then (G (s a)).2 else (G (s a)).1))
      (2*(n^2+1)*n^8 + (n^2+1)*3) := by
  let Q := bits (fun a => (G (s a)).1) ∪ bits (fun a => (G (s a)).2)
  have h : Build P Q (2*(n^2+1)*n^8) := (expand hc s).mono hs (Set.Subset.refl _) le_rfl
  suffices h' : Build (P ∪ Q) (bits (fun a => if x a then (G (s a)).2 else (G (s a)).1))
      ((n^2+1)*3) from
    (h.thenDo h').mono (Set.Subset.refl _) Set.subset_union_right le_rfl
  apply Build.byBits
  intro i
  let l := fun a => bit (enc (G (s a)).1) i.val
  let r := fun a => bit (enc (G (s a)).2) i.val
  have hl : l ∈ P ∪ Q := Or.inr (Or.inl ⟨i.val, i.isLt, fun _ => rfl⟩)
  have hr : r ∈ P ∪ Q := Or.inr (Or.inr ⟨i.val, i.isLt, fun _ => rfl⟩)
  have e : (fun a => bit (enc (if x a then (G (s a)).2 else (G (s a)).1)) i.val) =
      (fun a => if x a then r a else l a) := by
    funext a
    cases x a <;> rfl
  rw [e]
  exact choose_gate (show x ∈ P ∪ Q from Or.inl hx) hl hr

theorem path {G : Seed n → Seed n × Seed n} (hc : Cheap G) (k : ℕ)
    (w : α → List Bool) (hw : ∀ a, (w a).length = k) (hp : wires k w ⊆ P)
    (s : α → Seed n) (hs : bits s ⊆ P) :
    Build P {fun a => (walk G (w a) (s a)).1}
      (k * (2*(n^2+1)*n^8 + (n^2+1)*3)) := by
  induction k generalizing w s P with
  | zero =>
    rw [zero_mul]
    apply Build.zero
    apply Set.singleton_subset_iff.mpr
    refine hs ⟨0, by omega, fun a => ?_⟩
    have e := List.eq_nil_of_length_eq_zero (hw a)
    simp [e, walk, bit, enc]
  | succ k ih =>
    let x := fun a => bit (w a) 0
    let u := fun a => (w a).tail
    let t := fun a => if x a then (G (s a)).2 else (G (s a)).1
    have hx : x ∈ P := hp ⟨0, by omega, fun _ => rfl⟩
    have hu : ∀ a, (u a).length = k := by simp [u, hw]
    have eq (a : α) : w a = x a :: u a := by
      unfold x u bit
      have hl := hw a
      cases hwa : w a with
      | nil => rw [hwa] at hl; simp at hl
      | cons => rfl
    have ht : wires k u ⊆ P := by
      rintro f ⟨i,hi,he⟩
      apply hp
      refine ⟨i+1, by omega, fun a => ?_⟩
      change bit (w a) (i+1) = f a
      rw [eq a]
      exact he a
    have e : (fun a => (walk G (w a) (s a)).1) = (fun a => (walk G (u a) (t a)).1) := by
      funext a
      rw [eq a]
      rfl
    rw [e, Nat.succ_mul, Nat.add_comm]
    have h₁ := next_seed hc hs hx
    have h₂ := ih u hu (ht.trans Set.subset_union_left) t (Set.subset_union_right (s := P))
    exact (h₁.thenDo h₂).mono (Set.Subset.refl _) Set.subset_union_right le_rfl

end SeedTree

open SeedTree

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R3_H3_R2.H2 := by
  intro q hq
  obtain ⟨m₀,hm₀⟩ := h2_bound q hq
  refine ⟨m₀, ?_⟩
  intro m hm
  let n := q*m
  obtain ⟨hn,hsize⟩ := hm₀ m hm
  change ∀ G : Seed n → Seed n × Seed n, Cheap G → ∀ s : Seed n, ∃ d, ok n d ∧
    d.1.length ≤ 2^m / (10*n) ∧ ∀ x : List Bool, x.length = n →
      run d x = bit (tree Prod.fst G n s) (addr x)
  intro G hc s
  let X := {x : List Bool // x.length = n}
  let w : X → List Bool := Subtype.val
  let P := wires n w
  have hw (a : X) : (w a).length = n := a.property
  have hp : P.Nonempty := ⟨fun a => bit (w a) 0, 0, hn, fun _ => rfl⟩
  have hs : bits (fun _ : X => s) ⊆ P ∪ constants X := by
    rintro f ⟨i,_,e⟩
    rw [← funext e]
    exact Or.inr (constant_mem _)
  have h := (add_constants hp).trans (path hc n w hw Set.subset_union_left (fun _ => s) hs)
  obtain ⟨d,hd,hl,he⟩ := Build.finish hw h
  refine ⟨d,hd,hl.trans hsize,?_⟩
  intro x hx
  rw [show bit (tree Prod.fst G n s) (addr x) = (walk G x s).1 by
    simpa only [hx] using tree_bit Prod.fst G x s]
  exact he ⟨x,hx⟩
