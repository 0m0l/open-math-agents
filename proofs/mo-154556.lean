import OMAStatements.S_mo_154556
import Mathlib

open OMA.S_mo_154556
namespace Weyl

variable {n : ℕ}

def vol (l : List (Coroot n)) (m : Fin n → ℕ) :=
  listProd (l.map fun c => corootEval c (fun i => m i + 1))

def unitW (j : Fin n) : Fin n → ℕ := fun i => if i = j then 1 else 0

def Good (l : List (Coroot n)) (d : ℕ) (k : Fin n) : Prop :=
  0 < vol l 0 ∧ (∀ j, d * vol l 0 ≤ vol l (unitW j)) ∧ vol l (unitW k) = d * vol l 0

instance (l : List (Coroot n)) (d : ℕ) (k : Fin n) : Decidable (Good l d k) := by
  unfold Good
  infer_instance

lemma fs_add (a b : Fin n → ℕ) :
    finSumNat (a + b) = finSumNat a + finSumNat b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSumNat]
    rw [show (fun i : Fin n => (a + b) i.succ) =
          (fun i : Fin n => a i.succ) + (fun i : Fin n => b i.succ) from rfl, ih]
    simp only [Pi.add_apply]
    omega

lemma fs_unit (c : Coroot n) (j : Fin n) :
    finSumNat (fun i => c i * unitW j i) = c j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [finSumNat]
    cases j using Fin.cases with
    | zero =>
      have hz : ∀ k, @finSumNat k (fun _ => 0) = 0 := by
        intro k
        induction k <;> simp [finSumNat, *]
      simp [unitW, hz]
    | succ j =>
      simpa [unitW, Ne.symm (Fin.succ_ne_zero j)] using ih (fun i => c i.succ) j

def ht (c : Coroot n) := finSumNat c

def ev (c : Coroot n) (m : Fin n → ℕ) := corootEval c (fun i => m i + 1)

lemma ev_zero (c : Coroot n) : ev c 0 = ht c := by
  simp [ev, corootEval, ht]

lemma ev_step (c : Coroot n) (a : Fin n → ℕ) (j : Fin n) :
    ev c (a + unitW j) = ev c a + c j := by
  unfold ev corootEval
  rw [← fs_unit c j, ← fs_add]
  congr 1
  funext i
  simp only [Pi.add_apply]
  ring

lemma ev_unit (c : Coroot n) (j : Fin n) : ev c (unitW j) = ht c + c j := by
  simpa [ev_zero] using ev_step c 0 j

lemma vcons (c : Coroot n) (l : List (Coroot n)) (m : Fin n → ℕ) :
    vol (c :: l) m = ev c m * vol l m := rfl

lemma vappend (l r : List (Coroot n)) (m : Fin n → ℕ) :
    vol (l ++ r) m = vol l m * vol r m := by
  induction l with
  | nil => exact (one_mul _).symm
  | cons c l ih => rw [List.cons_append, vcons, vcons, ih, mul_assoc]

lemma ev_mono (c : Coroot n) {a b : Fin n → ℕ} (h : ∀ i, a i ≤ b i) :
    ev c a ≤ ev c b := by
  have aux : ∀ {k} (f g : Fin k → ℕ), (∀ i, f i ≤ g i) → finSumNat f ≤ finSumNat g := by
    intro k
    induction k with
    | zero => intros; exact le_rfl
    | succ k ih =>
      intro f g h
      simp only [finSumNat]
      exact Nat.add_le_add (h 0) (ih _ _ fun i => h i.succ)
  exact aux _ _ fun i => Nat.mul_le_mul_left _ (Nat.succ_le_succ (h i))

lemma mono (l : List (Coroot n)) {a b : Fin n → ℕ} (h : ∀ i, a i ≤ b i) :
    vol l a ≤ vol l b := by
  induction l with
  | nil => exact le_rfl
  | cons c l ih => exact Nat.mul_le_mul (ev_mono c h) ih

lemma low (l : List (Coroot n)) (a : Fin n → ℕ) : vol l 0 ≤ vol l a :=
  mono l fun _ => Nat.zero_le _

lemma gain (l : List (Coroot n)) (a : Fin n → ℕ) (j : Fin n) :
    vol l a + vol l (unitW j) ≤ vol l (a + unitW j) + vol l 0 := by
  induction l with
  | nil => exact le_rfl
  | cons c l ih =>
    simp only [vcons, ev_step, ev_unit, ev_zero]
    have h := ev_mono c (a := 0) (b := a) (fun _ => Nat.zero_le _)
    rw [ev_zero] at h
    have h₁ := mono l (a := a) (b := a + unitW j) (fun i => Nat.le_add_right _ _)
    have h₂ := mono l (a := unitW j) (b := a + unitW j) (fun i => Nat.le_add_left _ _)
    obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le h
    rw [hx]
    nlinarith only [Nat.mul_le_mul_left (ht c) ih, Nat.mul_le_mul_left (c j) h₂,
      Nat.mul_le_mul_left x h₁]

lemma fs_zero : @finSumNat n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg (0 + ·) ih).trans (zero_add _)

lemma fs_one (i : Fin n) : finSumNat (unitW i) = 1 := by
  simpa using fs_unit (fun _ => 1) i

lemma fs_pos {b : Fin n → ℕ} (h : IsNontrivialWeight b) : 0 < finSumNat b := by
  obtain ⟨i, hi⟩ := h
  have he : b = (b - unitW i) + unitW i := by
    funext j
    simp only [Pi.add_apply, Pi.sub_apply, unitW]
    split <;> subst_vars <;> omega
  rw [he, fs_add, fs_one]
  omega

lemma grow {l : List (Coroot n)} {d : ℕ} {k : Fin n} (g : Good l d k) (hd : 2 ≤ d)
    (a b : Fin n → ℕ) :
    vol l a + finSumNat b * vol l 0 ≤ vol l (a + b) := by
  by_cases hb : IsNontrivialWeight b
  · obtain ⟨i, hi⟩ := hb
    let u := b - unitW i
    have he : b = u + unitW i := by
      funext j
      simp only [u, Pi.add_apply, Pi.sub_apply, unitW]
      split <;> subst_vars <;> omega
    have hs : finSumNat b = finSumNat u + 1 := by rw [he, fs_add, fs_one]
    have ih := grow g hd a u
    have h := (Nat.mul_le_mul_right (vol l 0) hd).trans (g.2.1 i)
    rw [hs, add_mul, one_mul, he, ← add_assoc a]
    have := gain l (a + u) i
    omega
  · have he : b = 0 := by
      funext i
      exact Nat.eq_zero_of_not_pos fun h => hb ⟨i, h⟩
    simp [he, fs_zero]
termination_by finSumNat b
decreasing_by exact hs.symm ▸ Nat.lt_succ_self _

def front (n b : ℕ) : Coroot n := fun i => if i.val < b then 1 else 0

lemma front_ht (b : ℕ) (h : b ≤ n) : ht (front n b) = b := by
  induction n generalizing b with
  | zero => have : b = 0 := by omega
            subst b; rfl
  | succ n ih =>
    cases b with
    | zero =>
      have : front (n+1) 0 = 0 := by ext; simp [front]
      rw [this]; exact fs_zero
    | succ b =>
      have e : (fun i : Fin n => front (n+1) (b+1) i.succ) = front n b := by ext; simp [front]
      unfold ht
      rw [finSumNat, e, show front (n+1) (b+1) 0 = 1 by simp [front], ← show ht (front n b) = finSumNat (front n b) from rfl, ih b (by omega), add_comm]

def line (n k : ℕ) := (List.range k).map fun i => front n (i+1)

lemma line_facts (k : ℕ) (h : k ≤ n) (z : Fin n) (hz : z.val = 0) :
    0 < vol (line n k) 0 ∧ vol (line n k) (unitW z) = (k+1) * vol (line n k) 0 := by
  induction k with
  | zero => exact ⟨Nat.zero_lt_one, (one_mul _).symm⟩
  | succ k ih =>
    obtain ⟨hp, he⟩ := ih (by omega)
    rw [show line n (k+1) = line n k ++ [front n (k+1)] by simp [line, List.range_succ]]
    simp only [vappend, vcons, ev_zero, ev_unit, front_ht _ h, he,
      show front n (k+1) z = 1 by simp [front, hz], show vol ([] : List (Coroot n)) = fun _ => 1 from rfl, mul_one]
    exact ⟨by positivity, by ring⟩

lemma line_bound (k : ℕ) (h : k ≤ n) (j : Fin n) (hj : j.val < k) :
    (k+1) * vol (line n k) 0 ≤ k * vol (line n k) (unitW j) := by
  cases k with
  | zero => omega
  | succ k =>
    rw [show line n (k+1) = line n k ++ [front n (k+1)] by simp [line, List.range_succ]]
    simp only [vappend, vcons, ev_zero, ev_unit, front_ht _ h,
      show front n (k+1) j = 1 by simp [front, hj], show vol ([] : List (Coroot n)) = fun _ => 1 from rfl, mul_one]
    calc
      _ = (k+1) * (vol (line n k) 0 * (k+1+1)) := by ring
      _ ≤ _ := by gcongr; exact low _ _

def Run (l : List (Coroot n)) (t r : ℕ) (z j : Fin n) : Prop :=
  0 < vol l 0 ∧
  t * vol l (unitW z) = (t+r) * vol l 0 ∧
  (t+r) * vol l 0 ≤ t * vol l (unitW j)

lemma run_map (t r : ℕ) (htp : 0 < t) (z j : Fin n) (f : ℕ → Coroot n)
    (hf : ∀ i < r, ht (f i) = t + r - 1 - i ∧ f i z = 1 ∧ 1 ≤ f i j) :
    Run ((List.range r).map f) t r z j := by
  induction r generalizing f with
  | zero =>
    change 0 < (1 : ℕ) ∧ t * 1 = (t+0) * 1 ∧ (t+0) * 1 ≤ t * 1
    simp
  | succ r ih =>
    obtain ⟨hp, h₁, h₂⟩ := ih (f ∘ Nat.succ) (by
      intro i hi
      obtain ⟨a,b,c⟩ := hf (i+1) (by omega)
      exact ⟨by change ht (f (i+1)) = _; omega,b,c⟩)
    obtain ⟨a,b,c⟩ := hf 0 (by omega)
    have h : ht (f 0) = t+r := by omega
    unfold Run
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [vcons, ev_unit, ev_zero, h, b]
    refine ⟨by positivity, ?_, ?_⟩
    · rw [mul_left_comm t, h₁, ← add_assoc]
    · rw [mul_left_comm t]
      exact Nat.mul_le_mul (by omega) h₂

def Fits (l : List (Coroot (n+1))) (d e : ℕ) :=
  0 < vol l 0 ∧ vol l (unitW 0) = d * vol l 0 ∧
  ∀ j : Fin n, d * vol l 0 ≤ e * vol l (unitW j.succ)

lemma scale {a b d e x y : ℕ} (ha : 0 < a) (h : b * x ≤ a * y) (hc : a*d ≤ b*e) :
    d*x ≤ e*y := by
  apply Nat.le_of_mul_le_mul_left _ ha
  calc
    _ = a*d*x := by ring
    _ ≤ b*e*x := Nat.mul_le_mul_right _ hc
    _ = e*(b*x) := by ring
    _ ≤ e*(a*y) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

lemma fitsA :
    Fits (line (n+1) (n+1)) (n+2) (n+1) := by
  obtain ⟨hp, he⟩ := line_facts (n+1) le_rfl (0 : Fin (n+1)) rfl
  exact ⟨hp, he, fun j => line_bound _ le_rfl _ j.succ.isLt⟩

lemma fits (hn : 0 < n) (c : Coroot (n+1)) (l : List (Coroot (n+1)))
    (d e t r : ℕ) (htp : 0 < t) (hc : 0 < ht c)
    (hl : Run l t r 0 (Fin.last n))
    (h₁ : (n+1) * (ht c + c 0) * (t+r) = t*d*ht c)
    (h₂ : n*d ≤ (n+1)*e) (h₃ : t*d ≤ (t+r)*e) :
    Fits (line (n+1) n ++ c :: l) d e := by
  obtain ⟨hp, he⟩ := line_facts n (Nat.le_succ n) (0 : Fin (n+1)) rfl
  obtain ⟨hlp, hz, hj⟩ := hl
  refine ⟨by rw [vappend, vcons, ev_zero]; positivity, ?_, ?_⟩
  · rw [vappend, vappend, vcons, vcons, ev_unit, ev_zero, he]
    apply Nat.eq_of_mul_eq_mul_left htp
    calc
      _ = vol (line (n+1) n) 0 * ((n+1) * (ht c + c 0)) * (t * vol l (unitW 0)) := by ring
      _ = vol (line (n+1) n) 0 * ((n+1) * (ht c + c 0) * (t+r)) * vol l 0 := by rw [hz]; ring
      _ = _ := by rw [h₁]; ring
  · intro j
    by_cases h : j.succ.val < n
    · have h' := scale hn (line_bound n (Nat.le_succ n) _ h) h₂
      rw [vappend, vappend, ← mul_assoc, ← mul_assoc]
      exact Nat.mul_le_mul h' (low _ _)
    · have h' : j.succ = Fin.last n := Fin.ext (by change j.succ.val = n; omega)
      have hs := scale htp hj h₃
      rw [h', vappend, vappend,
        vcons, vcons, ← mul_assoc (vol _ 0), ← mul_assoc (vol _ (unitW _)),
        mul_left_comm d, mul_left_comm e]
      exact Nat.mul_le_mul (Nat.mul_le_mul (low _ _) (ev_mono _ fun _ => Nat.zero_le _)) hs

def Split (l : List (Coroot (n+1))) (r : List (Coroot (n+1))) (s : List (Coroot n)) :=
  ∀ m, vol l m = vol r m * vol s (fun i => m i.succ)

lemma extend {l r : List (Coroot (n+1))} {s : List (Coroot n)} {d e : ℕ}
    {k : Fin n} (hs : Split l r s) (hr : Fits r d e) (g : Good s e k) :
    Good l d 0 := by
  have hz : vol l 0 = vol r 0 * vol s 0 := hs 0
  have he : vol l (unitW 0) = d * vol l 0 := by
    rw [hs, show (fun i : Fin n => unitW (0 : Fin (n+1)) i.succ) = 0 by ext; simp [unitW],
      hr.2.1, hz, mul_assoc]
  refine ⟨hz.symm ▸ Nat.mul_pos hr.1 g.1, ?_, he⟩
  intro j
  cases j using Fin.cases with
  | zero => exact he.ge
  | succ j =>
    rw [hs (unitW j.succ), show (fun i : Fin n => unitW j.succ i.succ) = unitW j by ext; simp [unitW],
      hz, ← mul_assoc]
    exact (Nat.mul_le_mul_right _ (hr.2.2 j)).trans (by
      rw [mul_comm e, mul_assoc]
      exact Nat.mul_le_mul_left _ (g.2.1 j))

lemma split_append {a b x y : List (Coroot (n+1))} {s u : List (Coroot n)}
    (h : Split a x s) (g : Split b y u) : Split (a ++ b) (x ++ y) (s ++ u) := by
  intro m
  rw [vappend, h, g, vappend, vappend]
  ring

lemma vslice {α : Type} (s : List α) (f : α → List (Coroot (n+1))) (g : α → List (Coroot n))
    (h : ∀ i ∈ s, ∀ m, vol (f i) m = vol (g i) (fun j => m j.succ)) (m : Fin (n+1) → ℕ) :
    vol (s.flatMap f) m = vol (s.flatMap g) (fun j => m j.succ) := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    rw [List.flatMap_cons, List.flatMap_cons, vappend, vappend,
      h i (by simp), ih (fun j hj => h j (by simp [hj]))]

lemma split_flat (k : ℕ) (f : ℕ → List (Coroot (n+1))) (g : ℕ → List (Coroot n))
    (h : ∀ i < k, ∀ m, vol (f (i+1)) m = vol (g i) (fun j => m j.succ)) :
    Split ((List.range (k+1)).flatMap f) (f 0) ((List.range k).flatMap g) := by
  intro m
  rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, vappend]
  exact congrArg (_ * ·) (vslice _ _ _ (fun i hi => h i (List.mem_range.mp hi)) m)

lemma shift_ev (f : Coroot (n+1)) (g : Coroot n)
    (h : f 0 = 0 ∧ ∀ j, f j.succ = g j) (m : Fin (n+1) → ℕ) :
    ev f m = ev g (fun j => m j.succ) := by
  unfold ev corootEval
  rw [finSumNat, h.1, zero_mul, zero_add]
  simp only [h.2]

lemma vmap (k : ℕ) (f : ℕ → Coroot (n+1)) (g : ℕ → Coroot n)
    (h : ∀ i < k, f i 0 = 0 ∧ ∀ j : Fin n, f i j.succ = g i j) (m : Fin (n+1) → ℕ) :
    vol ((List.range k).map f) m = vol ((List.range k).map g) (fun j => m j.succ) := by
  unfold vol
  rw [List.map_map, List.map_map]
  apply congrArg listProd
  exact List.map_congr_left fun i hi => shift_ev _ _ (h i (List.mem_range.mp hi)) m

lemma split_map (k : ℕ) (f : ℕ → Coroot (n+1)) (g : ℕ → Coroot n)
    (h : ∀ i < k, f (i+1) 0 = 0 ∧ ∀ j : Fin n, f (i+1) j.succ = g i j) :
    Split ((List.range (k+1)).map f) [f 0] ((List.range k).map g) := by
  intro m
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, vcons, vcons, vmap k (f ∘ Nat.succ) g h m,
    show vol ([] : List (Coroot (n+1))) m = 1 from rfl, mul_one]

def short (n : ℕ) : List (Coroot n) :=
  (List.range n).flatMap fun i =>
    (List.range (n-i-1)).map fun d =>
      fun k : Fin n => if i ≤ k.val ∧ k.val < i+1+d then 1 else 0

def midB (n i : ℕ) : Coroot n := fun k =>
  if k.val = n-1 then 1 else if i ≤ k.val ∧ k.val < n-1 then 2 else 0
def midC (n i : ℕ) : Coroot n := fun k => if i ≤ k.val then 1 else 0
def midD (n i : ℕ) : Coroot n := fun k =>
  if k.val = n-1 then 1 else if i ≤ k.val ∧ k.val < n-2 then 1 else 0

def endB (n i d : ℕ) : Coroot n := fun k =>
  if k.val = n-1 then 1
  else if i+1+d ≤ k.val ∧ k.val < n-1 then 2
  else if i ≤ k.val ∧ k.val < i+1+d then 1 else 0
def endC (n i d : ℕ) : Coroot n := fun k =>
  if i+1+d ≤ k.val then 2 else if i ≤ k.val ∧ k.val < i+1+d then 1 else 0
def endD (n i d : ℕ) : Coroot n := fun k =>
  if k.val = n-1 ∨ k.val = n-2 then 1
  else if i+1+d ≤ k.val ∧ k.val < n-2 then 2
  else if i ≤ k.val ∧ k.val < i+1+d then 1 else 0

lemma splitA : Split (posCorootsA (n+1)) (line (n+1) (n+1)) (posCorootsA n) := by
  unfold posCorootsA
  have he : line (n+1) (n+1) = (List.range (n+1-0)).map (fun d =>
      fun k : Fin (n+1) => if 0 ≤ k.val ∧ k.val ≤ 0+d then 1 else 0) := by
    simp [line]
    intros; ext; simp [front]
  rw [he]
  apply split_flat
  intro i hi m
  rw [Nat.succ_sub_succ_eq_sub]
  apply vmap
  intro d hd
  constructor
  · simp
  · intro j
    simp only [Fin.val_succ]; split_ifs <;> omega

lemma splitShort : Split (short (n+1)) (line (n+1) n) (short n) := by
  unfold short
  have he : line (n+1) n = (List.range (n+1-0-1)).map (fun d =>
      fun k : Fin (n+1) => if 0 ≤ k.val ∧ k.val < 0+1+d then 1 else 0) := by
    simp [line, Nat.add_comm 1]
    intros; ext; simp [front]
  rw [he]
  apply split_flat
  intro i hi m
  rw [Nat.succ_sub_succ_eq_sub]
  apply vmap
  intro d hd
  constructor
  · simp
  · intro j
    simp only [Fin.val_succ]; split_ifs <;> omega

def row (c : Coroot (n+1)) (r : ℕ) (f : ℕ → Coroot (n+1)) :=
  (line (n+1) n ++ [c]) ++ (List.range r).map f

lemma splitB (hn : 3 ≤ n) : Split (posCorootsB (n+1))
    (row (midB (n+1) 0) n (endB (n+1) 0)) (posCorootsB n) := by
  change Split (short (n+1) ++ (List.range (n+1)).map (midB (n+1)) ++
    (List.range (n+1)).flatMap (fun i => (List.range (n+1-i-1)).map (endB (n+1) i)))
    ((line (n+1) n ++ [midB (n+1) 0]) ++ (List.range n).map (endB (n+1) 0))
    (short n ++ (List.range n).map (midB n) ++
      (List.range n).flatMap (fun i => (List.range (n-i-1)).map (endB n i)))

  refine split_append (split_append splitShort ?_) ?_
  · apply split_map
    intro i hi
    constructor
    · simp (disch := omega) [midB]; omega
    · intro a
      simp only [midB, Fin.val_succ]
      split_ifs <;> omega
  · apply split_flat
    intro i hi m
    rw [show (n+1-(i+1)-1) = (n-i-1) by omega]
    apply vmap
    intro d hd
    constructor
    · simp (disch := omega) [endB]; omega
    · intro a
      simp only [endB, Fin.val_succ]
      split_ifs <;> omega

lemma splitC (_hn : 3 ≤ n) : Split (posCorootsC (n+1))
    (row (midC (n+1) 0) n (endC (n+1) 0)) (posCorootsC n) := by
  change Split (short (n+1) ++ (List.range (n+1)).map (midC (n+1)) ++
    (List.range (n+1)).flatMap (fun i => (List.range (n+1-i-1)).map (endC (n+1) i)))
    ((line (n+1) n ++ [midC (n+1) 0]) ++ (List.range n).map (endC (n+1) 0))
    (short n ++ (List.range n).map (midC n) ++
      (List.range n).flatMap (fun i => (List.range (n-i-1)).map (endC n i)))

  refine split_append (split_append splitShort ?_) ?_
  · apply split_map
    intro i hi
    constructor
    · simp (disch := omega) [midC]
    · intro a
      simp only [midC, Fin.val_succ]
      split_ifs <;> omega
  · apply split_flat
    intro i hi m
    rw [show (n+1-(i+1)-1) = (n-i-1) by omega]
    apply vmap
    intro d hd
    constructor
    · simp (disch := omega) [endC]
    · intro a
      simp only [endC, Fin.val_succ]
      split_ifs <;> omega

lemma splitD (hn : 3 ≤ n) : Split (posCorootsD (n+1))
    (row (midD (n+1) 0) (n-1) (endD (n+1) 0)) (posCorootsD n) := by
  change Split (short (n+1) ++ (List.range (n+1-1)).map (midD (n+1)) ++
    (List.range (n+1-1)).flatMap (fun i => (List.range (n+1-2-i)).map (endD (n+1) i)))
    ((line (n+1) n ++ [midD (n+1) 0]) ++ (List.range (n-1)).map (endD (n+1) 0))
    (short n ++ (List.range (n-1)).map (midD n) ++
      (List.range (n-1)).flatMap (fun i => (List.range (n-2-i)).map (endD n i)))
  rw [show n+1-1 = n-1+1 by omega, show n-1 = n+1-2-0 by omega]
  refine split_append (split_append splitShort ?_) ?_
  · apply split_map
    intro i hi
    constructor
    · simp (disch := omega) [midD]; omega
    · intro a
      simp only [midD, Fin.val_succ]
      split_ifs <;> omega
  · apply split_flat
    intro i hi m
    rw [show (n+1-2-(i+1)) = (n-2-i) by omega]
    apply vmap
    intro d hd
    constructor
    · simp (disch := omega) [endD]; omega
    · intro a
      simp only [endD, Fin.val_succ]
      split_ifs <;> omega

lemma count (c : Coroot n) (a b : ℕ) (ha : a ≤ n) (hb : b ≤ n)
    (h : ∀ i, c i + front n a i = front n n i + front n b i) :
    ht c + a = n + b := by
  have he : c + front n a = front n n + front n b := funext h
  have hh := congrArg finSumNat he
  rw [fs_add, fs_add] at hh
  change ht c + ht (front n a) = ht (front n n) + ht (front n b) at hh
  rwa [front_ht _ ha, front_ht _ le_rfl, front_ht _ hb] at hh

lemma fitsB (hn : 3 ≤ n) : Fits (row (midB (n+1) 0) (n) (endB (n+1) 0))
    (2*(n+1)+1) (2*n+1) := by
  have hm : ht (midB (n+1) 0) = 2*n+1 := by
    have := count (midB (n+1) 0) 0 n (by omega) (by omega) (by
      intro i
      simp only [midB, front]
      split_ifs <;> omega)
    omega
  have hv : midB (n+1) 0 0 = 2 := by
    simp [midB, show 0 ≠ n by omega, show 0 < n by omega]
  simp only [row, List.append_assoc, List.cons_append, List.nil_append]
  apply fits (by omega) _ _ _ _ (n+1) (n) (by omega) (by omega)
  · apply run_map _ _ (by omega)
    intro i hi
    have := count (endB (n+1) 0 i) (i+1) (n) (by omega) (by omega) (by
      intro j
      simp only [endB, front]
      split_ifs <;> omega)
    refine ⟨by omega, ?_, ?_⟩ <;> simp [endB, show 0 ≠ n by omega]
  · rw [hm, hv]
    ring
  · nlinarith
  · nlinarith

lemma fitsC (hn : 3 ≤ n) : Fits (row (midC (n+1) 0) (n) (endC (n+1) 0))
    (2*(n+1)) (2*n) := by
  have hm : ht (midC (n+1) 0) = n+1 := by
    have := count (midC (n+1) 0) 0 0 (by omega) (by omega) (by
      intro i
      simp only [midC, front]
      split_ifs <;> omega)
    omega
  have hv : midC (n+1) 0 0 = 1 := by
    simp [midC]
  simp only [row, List.append_assoc, List.cons_append, List.nil_append]
  apply fits (by omega) _ _ _ _ (n+2) (n) (by omega) (by omega)
  · apply run_map _ _ (by omega)
    intro i hi
    have := count (endC (n+1) 0 i) (i+1) (n+1) (by omega) (by omega) (by
      intro j
      simp only [endC, front]
      split_ifs <;> omega)
    refine ⟨by omega, ?_, ?_⟩ <;> simp [endC, show 1+i ≤ n by omega]
  · rw [hm, hv]
    ring
  · nlinarith
  · nlinarith

lemma fitsD (hn : 3 ≤ n) : Fits (row (midD (n+1) 0) (n-1) (endD (n+1) 0))
    (2*(n+1)) (2*n) := by
  have hm : ht (midD (n+1) 0) = n := by
    have := count (midD (n+1) 0) n (n-1) (by omega) (by omega) (by
      intro i
      simp only [midD, front]
      split_ifs <;> omega)
    omega
  have hv : midD (n+1) 0 0 = 1 := by
    simp [midD, show 0 ≠ n by omega, show 0 < n-1 by omega]
  simp only [row, List.append_assoc, List.cons_append, List.nil_append]
  apply fits (by omega) _ _ _ _ (n+1) (n-1) (by omega) (by omega)
  · apply run_map _ _ (by omega)
    intro i hi
    have := count (endD (n+1) 0 i) (i+1) (n-1) (by omega) (by omega) (by
      intro j
      simp only [endD, front]
      split_ifs <;> omega)
    refine ⟨by omega, ?_, ?_⟩ <;> simp [endD, show 0 ≠ n by omega, show 0 ≠ n-1 by omega]
  · rw [hm, hv, show n+1+(n-1) = 2*n by omega]
    ring
  · nlinarith
  · rw [show n+1+(n-1) = 2*n by omega]
    nlinarith

lemma goodA (h : 1 ≤ n) : ∃ k, Good (posCorootsA n) (n+1) k := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨0, by decide +kernel⟩
  | succ n _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨0, extend splitA fitsA hk⟩

lemma goodB (h : 3 ≤ n) : ∃ k, Good (posCorootsB n) (2*n+1) k := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨0, by decide +kernel⟩
  | succ n hn ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨0, extend (splitB hn) (fitsB hn) hk⟩

lemma goodC (h : 3 ≤ n) : ∃ k, Good (posCorootsC n) (2*n) k := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨0, by decide +kernel⟩
  | succ n hn ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨0, extend (splitC hn) (fitsC hn) hk⟩

lemma goodD (h : 4 ≤ n) : ∃ k, Good (posCorootsD n) (2*n) k := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨0, by decide +kernel⟩
  | succ n hn ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨0, extend (splitD (by omega)) (fitsD (by omega)) hk⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma goodE6 : Good posCorootsE6 27 0 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma goodE7 : Good posCorootsE7 56 6 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma goodE8 : Good posCorootsE8 248 7 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma goodF4 : Good posCorootsF4 26 3 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma goodG2 : Good posCorootsG2 7 0 := by decide +kernel

lemma allGood (X : CartanType) : ∃ k, Good (posCoroots X) (minNontrivialDim X) k := by
  cases X with
  | A n h => exact goodA h
  | B n h =>
    by_cases hn : n = 2
    · subst n
      exact ⟨(1 : Fin 2), show Good (posCorootsB 2) 4 1 by decide +kernel⟩
    · simp only [minNontrivialDim, if_neg hn]
      exact goodB (n := n) (by omega)
  | C n h => exact goodC h
  | D n h => exact goodD h
  | E6 => exact ⟨_, goodE6⟩
  | E7 => exact ⟨_, goodE7⟩
  | E8 => exact ⟨_, goodE8⟩
  | F4 => exact ⟨_, goodF4⟩
  | G2 => exact ⟨_, goodG2⟩

lemma bounds (X : CartanType) :
    2 ≤ minNontrivialDim X ∧ X.rank + 1 ≤ minNontrivialDim X := by
  cases X <;> simp only [CartanType.rank, minNontrivialDim] <;> (try split_ifs) <;> omega

lemma den (X : CartanType) : 0 < weylDen X := by
  obtain ⟨_, g⟩ := allGood X
  exact g.1

lemma strict (X : CartanType) (a b : Fin X.rank → ℕ)
    (h : ∀ i, a i ≤ b i) (hs : ∃ i, a i < b i) : weylNum X a < weylNum X b := by
  obtain ⟨i, hi⟩ := hs
  obtain ⟨k, g⟩ := allGood X
  have hp : IsNontrivialWeight (b - a) := ⟨i, Nat.sub_pos_of_lt hi⟩
  have he : a + (b - a) = b := by ext j; exact Nat.add_sub_of_le (h j)
  have hg := grow g (bounds X).1 a (b-a)
  rw [he] at hg
  exact lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.mul_pos (fs_pos hp) g.1)) hg

lemma below {m : Fin n → ℕ} (i : Fin n) (hi : 0 < m i) : ∀ j, unitW i j ≤ m j := by
  intro j
  unfold unitW
  split <;> subst_vars <;> omega

lemma sharp (X : CartanType) :
    (∀ m : Fin X.rank → ℕ, IsNontrivialWeight m →
      minNontrivialDim X * weylDen X ≤ weylNum X m) ∧
    ∃ m : Fin X.rank → ℕ, IsNontrivialWeight m ∧
      weylNum X m = minNontrivialDim X * weylDen X := by
  obtain ⟨k, g⟩ := allGood X
  refine ⟨?_, unitW k, ⟨k, by simp [unitW]⟩, g.2.2⟩
  rintro m ⟨i, hi⟩
  exact (g.2.1 i).trans (mono _ (below i hi))

lemma complexity (X : CartanType) (m : Fin X.rank → ℕ) (h : IsNontrivialWeight m) :
    (X.rank + weightSum m) * weylDen X ≤ weylNum X m := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨_, g⟩ := allGood X
  have he : unitW i + (m - unitW i) = m := by
    ext j
    exact Nat.add_sub_of_le (below i hi j)
  have hs : weightSum m = 1 + finSumNat (m - unitW i) := by
    unfold weightSum
    conv => lhs; rw [← he, fs_add, fs_one]
  rw [hs, ← add_assoc, add_mul]
  have hg := grow g (bounds X).1 (unitW i) (m - unitW i)
  rw [he] at hg
  exact (Nat.add_le_add_right ((Nat.mul_le_mul_right _ (bounds X).2).trans (g.2.1 i)) _).trans hg

lemma cutoff (D : ℕ) (r : IrrepSpec) (h : IsNontrivialWeight r.weight)
    (hd : weylNum r.cartan r.weight ≤ D * weylDen r.cartan) : r.complexity ≤ D :=
  Nat.le_of_mul_le_mul_right ((complexity _ _ h).trans hd) (den _)

def family (n : ℕ) : Fin 9 → CartanType :=
  ![.A (max n 1) (le_max_right _ _), .B (max n 2) (le_max_right _ _),
    .C (max n 3) (le_max_right _ _), .D (max n 4) (le_max_right _ _),
    .E6, .E7, .E8, .F4, .G2]

lemma family_surj (X : CartanType) : ∃ i, family X.rank i = X := by
  cases X with
  | A n h => exact ⟨0, by change CartanType.A (max n 1) _ = _; simp [max_eq_left h]⟩
  | B n h => exact ⟨1, by change CartanType.B (max n 2) _ = _; simp [max_eq_left h]⟩
  | C n h => exact ⟨2, by change CartanType.C (max n 3) _ = _; simp [max_eq_left h]⟩
  | D n h => exact ⟨3, by change CartanType.D (max n 4) _ = _; simp [max_eq_left h]⟩
  | E6 => exact ⟨4, rfl⟩
  | E7 => exact ⟨5, rfl⟩
  | E8 => exact ⟨6, rfl⟩
  | F4 => exact ⟨7, rfl⟩
  | G2 => exact ⟨8, rfl⟩

lemma le_sum (a : Fin n → ℕ) (i : Fin n) : a i ≤ finSumNat a := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [finSumNat]
    cases i using Fin.cases with
    | zero => exact Nat.le_add_right _ _
    | succ i => exact (ih (fun j => a j.succ) i).trans (Nat.le_add_left _ _)

lemma finite_bound (D : ℕ) : {r : IrrepSpec | r.complexity ≤ D}.Finite := by
  have ht : {X : CartanType | X.rank ≤ D}.Finite := by
    refine (Set.finite_range (fun p : Fin (D+1) × Fin 9 => family p.1 p.2)).subset ?_
    intro X h
    obtain ⟨i, hi⟩ := family_surj X
    exact ⟨(⟨X.rank, Nat.lt_succ_of_le h⟩, i), hi⟩
  let T := {X : CartanType // X.rank ≤ D}
  let : Fintype T := ht.fintype
  let F : (Σ X : T, Fin X.val.rank → Fin (D+1)) → IrrepSpec :=
    fun p => ⟨p.1.val, fun i => (p.2 i).val⟩
  refine (Set.finite_range F).subset ?_
  rintro ⟨X,m⟩ h
  change X.rank + finSumNat m ≤ D at h
  exact ⟨⟨⟨X, by omega⟩, fun i => ⟨m i, by have := le_sum m i; omega⟩⟩, rfl⟩

lemma listing (P : ℕ → IrrepSpec → Prop) (h : ∀ D r, P D r → r.complexity ≤ D) :
    ∃ f : ℕ → List IrrepSpec, (∀ D r, r ∈ f D ↔ P D r) ∧ ∀ D, (f D).Nodup := by
  have hf (D : ℕ) : {r | P D r}.Finite := (finite_bound D).subset fun r => h D r
  refine ⟨fun D => (hf D).toFinset.toList, fun D r => ?_, fun D => Finset.nodup_toList _⟩
  exact Finset.mem_toList.trans (hf D).mem_toFinset

end Weyl

open Weyl

theorem OMA.solution : type_of% @OMA.S_mo_154556.main := by
  refine ⟨fun X => ⟨den X, fun _ _ h => mono (posCoroots X) h, strict X⟩,
    sharp, complexity, ?_, ?_⟩
  · obtain ⟨f, hf, hn⟩ := listing (fun D r => IsNontrivialWeight r.weight ∧
        weylNum r.cartan r.weight ≤ D * weylDen r.cartan)
      (fun D r h => cutoff D r h.1 h.2)
    refine ⟨f, fun D r => (hf D r).mp, fun D r h hd => (hf D r).mpr ⟨h, hd⟩, hn, ?_⟩
    intro D E h r hr
    obtain ⟨hp, hd⟩ := (hf D r).mp hr
    exact (hf E r).mpr ⟨hp, hd.trans (Nat.mul_le_mul_right _ h)⟩
  · obtain ⟨f, hf, hn⟩ := listing (fun N r => IsNontrivialWeight r.weight ∧ r.complexity = N)
      (fun _ _ h => h.2.le)
    refine ⟨f, fun N r => (hf N r).mp, fun N r h he => (hf N r).mpr ⟨h, he⟩, hn, ?_⟩
    intro D r h hd
    exact ⟨r.complexity, cutoff D r h hd, (hf _ r).mpr ⟨h, rfl⟩⟩
