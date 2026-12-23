import OMAStatements.S_oeis_a201696
import Mathlib

namespace TMEngine2

open Finset

/-- One transfer step on weight vectors: `W f N w s = ∑ k < N, w (f s k)`. -/
def W (f : ℕ → ℕ → ℕ) (N : ℕ) (w : ℕ → ℕ) (s : ℕ) : ℕ := ∑ k ∈ range N, w (f s k)

theorem sum_sem {α : Type*} [Fintype α] {N : ℕ} (e : α ≃ Fin N)
    (sem : ∀ n : ℕ, (Fin (n + 1) → α) → ℕ) (f : ℕ → ℕ → ℕ) (ι : ℕ → ℕ)
    (h0 : ∀ x : Fin 1 → α, sem 0 x = ι (e (x 0)))
    (hs : ∀ n (x : Fin (n + 2) → α), sem (n + 1) x = f (sem n (Fin.init x)) (e (x (Fin.last _)))) :
    ∀ n (w : ℕ → ℕ), ∑ x : Fin (n + 1) → α, w (sem n x) = ∑ k ∈ range N, (W f N)^[n] w (ι k) := by
  intro n
  induction n with
  | zero =>
    intro w
    rw [← (Equiv.funUnique (Fin 1) α).symm.sum_comp]
    simp only [Function.iterate_zero, id]
    rw [← Fin.sum_univ_eq_sum_range (fun k => w (ι k)), ← e.sum_comp]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [h0]; rfl
  | succ n ih =>
    intro w
    rw [← (Fin.snocEquiv (fun _ => α)).sum_comp, Fintype.sum_prod_type_right]
    have : ∀ y : Fin (n + 1) → α, ∑ c : α, w (sem (n + 1) ((Fin.snocEquiv fun _ => α) (c, y)))
        = W f N w (sem n y) := by
      intro y
      unfold W
      rw [← Fin.sum_univ_eq_sum_range (fun k => w (f (sem n y) k)), ← e.sum_comp]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hs, show ((Fin.snocEquiv fun _ => α) (c, y)) = Fin.snoc y c from
        funext fun i => Fin.snocEquiv_apply _ _ i, Fin.init_snoc, Fin.snoc_last]
    simp_rw [this]
    rw [ih, Function.iterate_succ_apply]

/-- Packed table lookup: field `s` of width `B` bits of the number `V`. -/
def pk (B V s : ℕ) : ℕ := V / 2 ^ (B * s) % 2 ^ B

theorem list_sum_filter (l : List ℕ) (w : ℕ → ℕ) (d : ℕ) (hd : w d = 0) :
    ((l.filter (fun t => t != d)).map w).sum = (l.map w).sum := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    by_cases h : t = d
    · subst h; simp [List.filter_cons, hd, ih]
    · simp [List.filter_cons, h, ih]

theorem sum_range_list (N : ℕ) (g : ℕ → ℕ) : ∑ k ∈ range N, g k = ((List.range N).map g).sum := by
  induction N with
  | zero => rfl
  | succ N ih => rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]; simp

/-- The transfer step on a live state, through its list of live successors. -/
theorem W_list (f : ℕ → ℕ → ℕ) (N d : ℕ) (w : ℕ → ℕ) (hd : w d = 0) (s : ℕ) (L : List ℕ)
    (hL : ((List.range N).map (f s)).filter (fun t => t != d) = L) :
    W f N w s = (L.map w).sum := by
  unfold W
  rw [← hL, list_sum_filter _ _ _ hd, List.map_map, sum_range_list]
  rfl

theorem iter_dead (f : ℕ → ℕ → ℕ) (N d : ℕ) (hfd : ∀ k < N, f d k = d) (w : ℕ → ℕ) (hw : w d = 0) :
    ∀ j, (W f N)^[j] w d = 0 := by
  intro j
  induction j with
  | zero => exact hw
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    unfold W
    exact Finset.sum_eq_zero fun k hk => by rw [hfd k (Finset.mem_range.mp hk)]; exact ih

section
variable (f : ℕ → ℕ → ℕ) (N d : ℕ) (D : List (ℕ × List ℕ))
  (hD : ∀ p ∈ D, ((List.range N).map (f p.1)).filter (fun t => t != d) = p.2)
  (hcl : ∀ p ∈ D, ∀ t ∈ p.2, t ∈ D.map Prod.fst)
  (hfd : ∀ k < N, f d k = d)

include hD hcl hfd in
theorem iter_table (w : ℕ → ℕ) (hw : w d = 0) (T : ℕ → ℕ → ℕ) (h0 : ∀ p ∈ D, w p.1 = T 0 p.1)
    (J : ℕ) (hT : ∀ j < J, ∀ p ∈ D, (p.2.map (T j)).sum = T (j + 1) p.1) :
    ∀ j ≤ J, ∀ p ∈ D, (W f N)^[j] w p.1 = T j p.1 := by
  intro j
  induction j with
  | zero => intro _ p hp; exact h0 p hp
  | succ j ih =>
    intro hj p hp
    rw [Function.iterate_succ_apply', W_list f N d _ (iter_dead f N d hfd w hw j) p.1 p.2 (hD p hp),
      ← hT j (by omega) p hp]
    congr 1
    apply List.map_congr_left
    intro t ht
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (hcl p hp t ht)
    exact ih (by omega) q hq

/-- A nonnegative linear combination `∑ c * V (m + i) s` over a list of pairs `(c, i)`. -/
def lin (V : ℕ → ℕ → ℕ) (P : List (ℕ × ℕ)) (m s : ℕ) : ℕ := (P.map fun p => p.1 * V (m + p.2) s).sum

theorem lin_succ (w : ℕ → ℕ) (P : List (ℕ × ℕ)) (m s : ℕ) :
    lin (fun j => (W f N)^[j] w) P (m + 1) s
      = ∑ k ∈ range N, lin (fun j => (W f N)^[j] w) P m (f s k) := by
  induction P with
  | nil => simp [lin]
  | cons p P ih =>
    simp only [lin, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Finset.sum_add_distrib, ← Finset.mul_sum,
      show m + 1 + p.2 = (m + p.2) + 1 by omega, Function.iterate_succ_apply']
    rfl

include hD hcl hfd in
theorem rec_lift (w : ℕ → ℕ) (hw : w d = 0) (P Q : List (ℕ × ℕ)) (m0 : ℕ)
    (hbase : ∀ p ∈ D, lin (fun j => (W f N)^[j] w) P m0 p.1 = lin (fun j => (W f N)^[j] w) Q m0 p.1) :
    ∀ m, m0 ≤ m → ∀ p ∈ D,
      lin (fun j => (W f N)^[j] w) P m p.1 = lin (fun j => (W f N)^[j] w) Q m p.1 := by
  have hlin0 : ∀ (P : List (ℕ × ℕ)) m, lin (fun j => (W f N)^[j] w) P m d = 0 := by
    intro P m
    unfold lin
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
    dsimp only
    rw [iter_dead f N d hfd w hw, mul_zero]
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact hbase
  | succ m _ ih =>
    intro p hp
    rw [lin_succ, lin_succ]
    have e1 := W_list f N d (lin (fun j => (W f N)^[j] w) P m) (hlin0 P m) p.1 p.2 (hD p hp)
    have e2 := W_list f N d (lin (fun j => (W f N)^[j] w) Q m) (hlin0 Q m) p.1 p.2 (hD p hp)
    change W f N (lin (fun j => (W f N)^[j] w) P m) p.1 = W f N (lin (fun j => (W f N)^[j] w) Q m) p.1
    rw [e1, e2]
    congr 1
    apply List.map_congr_left
    intro t ht
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (hcl p hp t ht)
    exact ih q hq
end

theorem lin_sum (V : ℕ → ℕ → ℕ) (ι : ℕ → ℕ) (N : ℕ) (P : List (ℕ × ℕ)) (m : ℕ) :
    (P.map fun p => p.1 * ∑ k ∈ range N, V (m + p.2) (ι k)).sum
      = ∑ k ∈ range N, lin V P m (ι k) := by
  induction P with
  | nil => simp [lin]
  | cons p P ih =>
    simp only [lin, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Finset.sum_add_distrib, Finset.mul_sum]

end TMEngine2

namespace TMEngine2

theorem forall_pair_snoc {n : ℕ} (P : Fin (n + 2) → Fin (n + 2) → Prop) :
    (∀ i j : Fin (n + 2), j.val = i.val + 1 → P i j) ↔
      (∀ i j : Fin (n + 1), j.val = i.val + 1 → P i.castSucc j.castSucc) ∧
        P (Fin.last n).castSucc (Fin.last (n + 1)) := by
  constructor
  · intro H
    exact ⟨fun i j h => H _ _ (by simpa using h), H _ _ (by simp)⟩
  · rintro ⟨H, Hl⟩ i j h
    by_cases hj : j.val < n + 1
    · exact H ⟨i.val, by omega⟩ ⟨j.val, hj⟩ h
    · have hj' : j = Fin.last _ := Fin.ext (by have := j.isLt; simp; omega)
      have hi' : i = (Fin.last n).castSucc := Fin.ext (by simp; omega)
      subst hj' hi'
      exact Hl

theorem forall_triple_snoc {n : ℕ} (P : Fin (n + 2) → Fin (n + 2) → Fin (n + 2) → Prop) :
    (∀ i j l : Fin (n + 2), j.val = i.val + 1 → l.val = j.val + 1 → P i j l) ↔
      (∀ i j l : Fin (n + 1), j.val = i.val + 1 → l.val = j.val + 1 → P i.castSucc j.castSucc l.castSucc) ∧
        (∀ i j : Fin (n + 2), j.val = i.val + 1 → j.val = n → P i j (Fin.last (n + 1))) := by
  constructor
  · intro H
    refine ⟨fun i j l h1 h2 => H _ _ _ (by simpa using h1) (by simpa using h2), fun i j h1 h2 => H _ _ _ h1 ?_⟩
    simp; omega
  · rintro ⟨H, Hl⟩ i j l h1 h2
    by_cases hl : l.val < n + 1
    · exact H ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨l.val, hl⟩ h1 h2
    · have hl' : l = Fin.last _ := Fin.ext (by have := l.isLt; simp; omega)
      subst hl'
      exact Hl i j h1 (by simp at h2; omega)

end TMEngine2

namespace A201696P

open Finset TMEngine2 OMA.S_oeis_a201696

instance lexDec {m q : ℕ} (u v : Fin m → Fin q) : Decidable (lexLE u v) :=
  inferInstanceAs (Decidable (u = v ∨ ∃ i : Fin m, (∀ j : Fin m, j < i → u j = v j) ∧ u i < v i))

abbrev Row := Fin 3 × Fin 3 × Fin 3 × Fin 3
abbrev St := Option (Row × Fin 3 × Fin 3 × Fin 3)

def encR (r : Row) : ℕ := r.1.val + 3 * r.2.1.val + 9 * r.2.2.1.val + 27 * r.2.2.2.val

def enc : St → ℕ
  | none => 2187
  | some (r, f0, f1, f2) => encR r + 81 * (f0.val + 3 * f1.val + 9 * f2.val)

def d3 (k i : ℕ) : Fin 3 := ⟨k / i % 3, Nat.mod_lt _ (by norm_num)⟩

def decR (k : ℕ) : Row := (d3 k 1, d3 k 3, d3 k 9, d3 k 27)

def dec (s : ℕ) : St :=
  if s < 2187 then some (decR s, d3 s 81, d3 s 243, d3 s 729) else none

theorem dec_enc : ∀ t : St, dec (enc t) = t := by decide +kernel

def vec (r : Row) : Fin 4 → Fin 3 := ![r.1, r.2.1, r.2.2.1, r.2.2.2]

def rowOK (u v : Fin 4 → Fin 3) : Prop := lexLE u v ∧ lexLE (bwd v) (bwd u)

instance (u v : Fin 4 → Fin 3) : Decidable (rowOK u v) :=
  inferInstanceAs (Decidable (lexLE u v ∧ lexLE (bwd v) (bwd u)))

/-- Flag update of one column pair (c above, d beside) with new entries a and b:
0 = equal so far, 1 = first difference has c < d and last difference has d > c,
2 = first difference has c < d and last difference has d < c, none = dead. -/
def upd (fl : Fin 3) (a b : Fin 3) : Option (Fin 3) :=
  if fl = 0 then (if a = b then some 0 else if a < b then some 1 else none)
  else if a = b then some fl else if a < b then some 1 else some 2

def updAll (f0 f1 f2 : Fin 3) (r : Row) : Option (Fin 3 × Fin 3 × Fin 3) :=
  match upd f0 r.1 r.2.1, upd f1 r.2.1 r.2.2.1, upd f2 r.2.2.1 r.2.2.2 with
  | some g0, some g1, some g2 => some (g0, g1, g2)
  | _, _, _ => none

def step : St → Row → St
  | none, _ => none
  | some (u, f0, f1, f2), r =>
    if rowOK (vec u) (vec r) then
      match updAll f0 f1 f2 r with
      | some (g0, g1, g2) => some (r, g0, g1, g2)
      | none => none
    else none

def start (r : Row) : St :=
  match updAll 0 0 0 r with
  | some (g0, g1, g2) => some (r, g0, g1, g2)
  | none => none

def f (s k : ℕ) : ℕ := enc (step (dec s) (decR k))
def ι (k : ℕ) : ℕ := enc (start (decR k))
def accS : St → ℕ
  | none => 0
  | some (_, f0, f1, f2) => if f0 ≠ 1 ∧ f1 ≠ 1 ∧ f2 ≠ 1 then 1 else 0
def acc (s : ℕ) : ℕ := accS (dec s)

def e : (Fin 4 → Fin 3) ≃ Fin 81 := finFunctionFinEquiv

theorem e_val (c : Fin 4 → Fin 3) :
    (e c : ℕ) = (c 0).val + 3 * (c 1).val + 9 * (c 2).val + 27 * (c 3).val := by
  unfold e
  rw [finFunctionFinEquiv_apply, Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
  norm_num
  ring

theorem decR_e (c : Fin 4 → Fin 3) : decR (e c) = (c 0, c 1, c 2, c 3) := by
  rw [e_val]
  have h0 := (c 0).isLt
  have h1 := (c 1).isLt
  have h2 := (c 2).isLt
  have h3 := (c 3).isLt
  simp only [decR, d3, Prod.mk.injEq, Fin.ext_iff]
  omega

theorem vec_eq (c : Fin 4 → Fin 3) : vec (c 0, c 1, c 2, c 3) = c := by
  funext i; fin_cases i <;> rfl

/-! Column-pair properties. Pair `j : Fin 3` compares columns `j.castSucc` and `j.succ`. -/

def PE {m : ℕ} (x : Fin m → Fin 4 → Fin 3) (j : Fin 3) : Prop := ∀ i, x i j.castSucc = x i j.succ
def PF {m : ℕ} (x : Fin m → Fin 4 → Fin 3) (j : Fin 3) : Prop :=
  ∃ i : Fin m, (∀ i' : Fin m, i'.val < i.val → x i' j.castSucc = x i' j.succ) ∧ x i j.castSucc < x i j.succ
def PL {m : ℕ} (x : Fin m → Fin 4 → Fin 3) (j : Fin 3) : Prop :=
  ∃ i : Fin m, (∀ i' : Fin m, i.val < i'.val → x i' j.succ = x i' j.castSucc) ∧ x i j.succ < x i j.castSucc

theorem lex_fwd {m : ℕ} (x : Fin m → Fin 4 → Fin 3) (j : Fin 3) :
    lexLE (fun i => x i j.castSucc) (fun i => x i j.succ) ↔ PE x j ∨ PF x j := by
  unfold lexLE PE PF
  rw [funext_iff]
  simp only [Fin.lt_def]

theorem lex_bwd {m : ℕ} (x : Fin m → Fin 4 → Fin 3) (j : Fin 3) :
    lexLE (bwd fun i => x i j.succ) (bwd fun i => x i j.castSucc) ↔ PE x j ∨ PL x j := by
  unfold lexLE PE PL bwd
  apply or_congr
  · rw [funext_iff]
    constructor
    · intro h i; have := h i.rev; rw [Fin.rev_rev] at this; exact this.symm
    · intro h i; exact (h i.rev).symm
  · constructor
    · rintro ⟨i, h1, h2⟩
      refine ⟨i.rev, fun i' hi' => ?_, h2⟩
      have := h1 i'.rev (by have := i.isLt; have := i'.isLt; rw [Fin.lt_def, Fin.val_rev]; rw [Fin.val_rev] at hi'; omega)
      rwa [Fin.rev_rev] at this
    · rintro ⟨i, h1, h2⟩
      refine ⟨i.rev, fun i' hi' => ?_, by rwa [Fin.rev_rev]⟩
      exact h1 i'.rev (by have := i.isLt; have := i'.isLt; rw [Fin.lt_def, Fin.val_rev] at hi'; rw [Fin.val_rev]; omega)

theorem PE_snoc {n : ℕ} (x : Fin (n + 2) → Fin 4 → Fin 3) (j : Fin 3) :
    PE x j ↔ PE (Fin.init x) j ∧ x (Fin.last _) j.castSucc = x (Fin.last _) j.succ := by
  unfold PE; rw [Fin.forall_fin_succ']; rfl

theorem PF_snoc {n : ℕ} (x : Fin (n + 2) → Fin 4 → Fin 3) (j : Fin 3) :
    PF x j ↔ PF (Fin.init x) j ∨ (PE (Fin.init x) j ∧ x (Fin.last _) j.castSucc < x (Fin.last _) j.succ) := by
  unfold PF PE
  rw [Fin.exists_fin_succ']
  apply or_congr
  · apply exists_congr; intro i
    apply and_congr_left; intro _
    rw [Fin.forall_fin_succ']
    simp only [Fin.val_castSucc, Fin.val_last]
    constructor
    · intro h i' hi'; exact h.1 i' hi'
    · intro h; exact ⟨h, fun hh => by have := i.isLt; omega⟩
  · apply and_congr_left; intro _
    rw [Fin.forall_fin_succ']
    simp only [Fin.val_castSucc, Fin.val_last, lt_self_iff_false, IsEmpty.forall_iff, and_true]
    constructor
    · intro h i'; exact h i' i'.isLt
    · intro h i' _; exact h i'

theorem PL_snoc {n : ℕ} (x : Fin (n + 2) → Fin 4 → Fin 3) (j : Fin 3) :
    PL x j ↔ x (Fin.last _) j.succ < x (Fin.last _) j.castSucc ∨
      (x (Fin.last _) j.succ = x (Fin.last _) j.castSucc ∧ PL (Fin.init x) j) := by
  unfold PL
  rw [Fin.exists_fin_succ']
  simp only [Fin.val_castSucc, Fin.val_last]
  rw [or_comm]
  apply or_congr
  · constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨fun i' hi' => by have := i'.isLt; omega, h⟩
  · constructor
    · rintro ⟨i, h1, h2⟩
      refine ⟨h1 (Fin.last _) (by simp; omega), i, fun i' hi' => h1 i'.castSucc (by simpa using hi'), h2⟩
    · rintro ⟨hl, i, h1, h2⟩
      refine ⟨i, fun i' hi' => ?_, h2⟩
      by_cases hc : i'.val < n + 1
      · exact h1 ⟨i'.val, hc⟩ hi'
      · have : i' = Fin.last _ := Fin.ext (by have := i'.isLt; simp; omega)
        subst this; exact hl

/-! The flag of a column pair. -/

open Classical in
noncomputable def flag {m : ℕ} (x : Fin m → Fin 4 → Fin 3) (j : Fin 3) : Fin 3 :=
  if PE x j then 0 else if PL x j then 2 else 1

def colsOK {m : ℕ} (x : Fin m → Fin 4 → Fin 3) : Prop := ∀ j : Fin 3, PE x j ∨ PF x j

def rowsOK {m : ℕ} (x : Fin m → Fin 4 → Fin 3) : Prop :=
  ∀ i i' : Fin m, i'.val = i.val + 1 → rowOK (x i) (x i')

open Classical in
noncomputable def semS {n : ℕ} (x : Fin (n + 1) → Fin 4 → Fin 3) : St :=
  if rowsOK x ∧ colsOK x then
    some ((x (Fin.last n) 0, x (Fin.last n) 1, x (Fin.last n) 2, x (Fin.last n) 3),
      flag x 0, flag x 1, flag x 2)
  else none

noncomputable def sem (n : ℕ) (x : Fin (n + 1) → Fin 4 → Fin 3) : ℕ := enc (semS x)

theorem PE_PF {m : ℕ} (x : Fin m → Fin 4 → Fin 3) (j : Fin 3) (h : PE x j) : ¬ PF x j := by
  rintro ⟨i, _, h2⟩; rw [h i] at h2; exact lt_irrefl _ h2

theorem PE_PL {m : ℕ} (x : Fin m → Fin 4 → Fin 3) (j : Fin 3) (h : PE x j) : ¬ PL x j := by
  rintro ⟨i, _, h2⟩; rw [h i] at h2; exact lt_irrefl _ h2

open Classical in
/-- One column pair under a new row: the flag update and liveness. -/
theorem upd_snoc {n : ℕ} (x : Fin (n + 2) → Fin 4 → Fin 3) (j : Fin 3)
    (hy : PE (Fin.init x) j ∨ PF (Fin.init x) j) :
    upd (flag (Fin.init x) j) (x (Fin.last _) j.castSucc) (x (Fin.last _) j.succ) =
      if PE x j ∨ PF x j then some (flag x j) else none := by
  have hE := PE_snoc x j
  have hF := PF_snoc x j
  have hL := PL_snoc x j
  set a := x (Fin.last _) j.castSucc
  set b := x (Fin.last _) j.succ
  unfold flag upd
  by_cases hEy : PE (Fin.init x) j
  · have hLy := PE_PL _ _ hEy
    rw [if_pos hEy, if_pos rfl]
    by_cases hab : a = b
    · have hEx : PE x j := hE.mpr ⟨hEy, hab⟩
      rw [if_pos hab, if_pos (Or.inl hEx), if_pos hEx]
    · have hEx : ¬ PE x j := fun h => hab (hE.mp h).2
      rw [if_neg hab]
      by_cases hlt : a < b
      · have hFx : PF x j := hF.mpr (Or.inr ⟨hEy, hlt⟩)
        have hLx : ¬ PL x j := by
          rw [hL]; rintro (h | ⟨_, h⟩)
          · exact lt_asymm h hlt
          · exact hLy h
        rw [if_pos hlt, if_pos (Or.inr hFx), if_neg hEx, if_neg hLx]
      · have hFx : ¬ PF x j := by
          rw [hF]; rintro (h | ⟨_, h⟩)
          · exact PE_PF _ _ hEy h
          · exact hlt h
        rw [if_neg hlt, if_neg (by tauto)]
  · have hFy : PF (Fin.init x) j := hy.resolve_left hEy
    have hEx : ¬ PE x j := fun h => hEy (hE.mp h).1
    have hFx : PF x j := hF.mpr (Or.inl hFy)
    rw [if_neg hEy, if_pos (Or.inr hFx), if_neg hEx]
    have hne : (if PL (Fin.init x) j then (2 : Fin 3) else 1) ≠ 0 := by split_ifs <;> decide
    rw [if_neg hne]
    by_cases hab : a = b
    · rw [if_pos hab]
      have : PL x j ↔ PL (Fin.init x) j := by
        rw [hL]; constructor
        · rintro (h | ⟨_, h⟩)
          · rw [hab] at h; exact absurd h (lt_irrefl _)
          · exact h
        · intro h; exact Or.inr ⟨hab.symm, h⟩
      by_cases hLy : PL (Fin.init x) j
      · rw [if_pos hLy, if_pos (this.mpr hLy)]
      · rw [if_neg hLy, if_neg (fun h => hLy (this.mp h))]
    · rw [if_neg hab]
      by_cases hlt : a < b
      · have hLx : ¬ PL x j := by
          rw [hL]; rintro (h | ⟨h, _⟩)
          · exact lt_asymm h hlt
          · exact hab h.symm
        rw [if_pos hlt, if_neg hLx]
      · have hba : b < a := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hab)
        rw [if_neg hlt, if_pos (hL.mpr (Or.inl hba))]

theorem PE_one (x : Fin 1 → Fin 4 → Fin 3) (j : Fin 3) : PE x j ↔ x 0 j.castSucc = x 0 j.succ := by
  unfold PE; rw [Fin.forall_fin_one]

theorem PF_one (x : Fin 1 → Fin 4 → Fin 3) (j : Fin 3) : PF x j ↔ x 0 j.castSucc < x 0 j.succ := by
  unfold PF; rw [Fin.exists_fin_one]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨fun i' hi' => by simp at hi', h⟩

theorem PL_one (x : Fin 1 → Fin 4 → Fin 3) (j : Fin 3) : PL x j ↔ x 0 j.succ < x 0 j.castSucc := by
  unfold PL; rw [Fin.exists_fin_one]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨fun i' hi' => absurd hi' (by have := i'.isLt; first | omega | simp | (simp; omega)), h⟩

open Classical in
theorem upd_zero (x : Fin 1 → Fin 4 → Fin 3) (j : Fin 3) :
    upd 0 (x 0 j.castSucc) (x 0 j.succ) = if PE x j ∨ PF x j then some (flag x j) else none := by
  unfold flag upd
  rw [PE_one, PF_one, PL_one, if_pos rfl]
  set a := x 0 j.castSucc
  set b := x 0 j.succ
  by_cases hab : a = b
  · rw [if_pos hab, if_pos (Or.inl hab), if_pos hab]
  · rw [if_neg hab, if_neg hab]
    by_cases hlt : a < b
    · rw [if_pos hlt, if_pos (Or.inr hlt), if_neg (not_lt.mpr hlt.le)]
    · rw [if_neg hlt, if_neg (by tauto)]

theorem pair_iff {Q : Fin 4 → Fin 4 → Prop} :
    (∀ j j' : Fin 4, j.val + 1 = j'.val → Q j j') ↔ ∀ j : Fin 3, Q j.castSucc j.succ := by
  constructor
  · intro H j; exact H _ _ (by simp)
  · intro H j j' h
    have hk : j.val < 3 := by have := j'.isLt; omega
    have e1 : j = (⟨j.val, hk⟩ : Fin 3).castSucc := Fin.ext rfl
    have e2 : j' = (⟨j.val, hk⟩ : Fin 3).succ := Fin.ext (by simp; omega)
    rw [e1, e2]; exact H _

theorem match_none (o1 o2 o3 : Option (Fin 3)) (r : Row) (h : o1 = none ∨ o2 = none ∨ o3 = none) :
    (match (match o1, o2, o3 with
      | some g0, some g1, some g2 => some (g0, g1, g2)
      | _, _, _ => none) with
      | some (g0, g1, g2) => some (r, g0, g1, g2)
      | none => (none : St)) = none := by
  rcases h with rfl | rfl | rfl <;> (try cases o1) <;> (try cases o2) <;> (try cases o3) <;> rfl

open Classical in
theorem semS_succ {n : ℕ} (x : Fin (n + 2) → Fin 4 → Fin 3) :
    semS x = step (semS (Fin.init x)) (x (Fin.last _) 0, x (Fin.last _) 1, x (Fin.last _) 2, x (Fin.last _) 3) := by
  have hrows : rowsOK x ↔ rowsOK (Fin.init x) ∧ rowOK (x (Fin.last n).castSucc) (x (Fin.last _)) :=
    forall_pair_snoc (fun i i' => rowOK (x i) (x i'))
  have hcolsy : colsOK x → colsOK (Fin.init x) := by
    intro h j
    rcases h j with h | h
    · exact Or.inl ((PE_snoc x j).mp h).1
    · rcases (PF_snoc x j).mp h with h | h
      · exact Or.inr h
      · exact Or.inl h.1
  unfold semS
  by_cases hy : rowsOK (Fin.init x) ∧ colsOK (Fin.init x)
  · rw [if_pos hy]
    simp only [step, vec_eq]
    have u0 := upd_snoc x 0 (hy.2 0)
    have u1 := upd_snoc x 1 (hy.2 1)
    have u2 := upd_snoc x 2 (hy.2 2)
    simp only [show ((0 : Fin 3).castSucc : Fin 4) = 0 from rfl, show ((0 : Fin 3).succ : Fin 4) = 1 from rfl,
      show ((1 : Fin 3).castSucc : Fin 4) = 1 from rfl, show ((1 : Fin 3).succ : Fin 4) = 2 from rfl,
      show ((2 : Fin 3).castSucc : Fin 4) = 2 from rfl, show ((2 : Fin 3).succ : Fin 4) = 3 from rfl] at u0 u1 u2
    by_cases hr : rowOK (Fin.init x (Fin.last n)) (x (Fin.last _))
    · rw [if_pos hr]
      simp only [updAll]
      rw [u0, u1, u2]
      by_cases hc : colsOK x
      · rw [if_pos ⟨hrows.mpr ⟨hy.1, hr⟩, hc⟩, if_pos (hc 0), if_pos (hc 1), if_pos (hc 2)]
      · rw [if_neg (fun h => hc h.2)]
        symm
        apply match_none
        unfold colsOK at hc
        push_neg at hc
        obtain ⟨j, hj⟩ := hc
        fin_cases j
        · left; rw [if_neg (by simpa using hj)]
        · right; left; rw [if_neg (by simpa using hj)]
        · right; right; rw [if_neg (by simpa using hj)]
    · rw [if_neg hr, if_neg (fun h => hr (hrows.mp h.1).2)]
  · rw [if_neg hy, if_neg (fun h => hy ⟨(hrows.mp h.1).1, hcolsy h.2⟩)]
    rfl

theorem sem_succ (n : ℕ) (x : Fin (n + 2) → Fin 4 → Fin 3) :
    sem (n + 1) x = f (sem n (Fin.init x)) (e (x (Fin.last _))) := by
  unfold sem f
  rw [dec_enc, decR_e, semS_succ]

open Classical in
theorem sem_zero (x : Fin 1 → Fin 4 → Fin 3) : sem 0 x = ι (e (x 0)) := by
  unfold sem ι
  rw [decR_e]
  congr 1
  have hrows : rowsOK x := by
    intro i i' h; have := i.isLt; have := i'.isLt; omega
  have u0 := upd_zero x 0
  have u1 := upd_zero x 1
  have u2 := upd_zero x 2
  simp only [show ((0 : Fin 3).castSucc : Fin 4) = 0 from rfl, show ((0 : Fin 3).succ : Fin 4) = 1 from rfl,
    show ((1 : Fin 3).castSucc : Fin 4) = 1 from rfl, show ((1 : Fin 3).succ : Fin 4) = 2 from rfl,
    show ((2 : Fin 3).castSucc : Fin 4) = 2 from rfl, show ((2 : Fin 3).succ : Fin 4) = 3 from rfl] at u0 u1 u2
  unfold semS start
  simp only [updAll]
  rw [u0, u1, u2]
  by_cases hc : colsOK x
  · rw [if_pos ⟨hrows, hc⟩, if_pos (hc 0), if_pos (hc 1), if_pos (hc 2)]
    rfl
  · rw [if_neg (fun h => hc h.2)]
    symm
    apply match_none
    unfold colsOK at hc
    push_neg at hc
    obtain ⟨j, hj⟩ := hc
    fin_cases j
    · left; rw [if_neg (by simpa using hj)]
    · right; left; rw [if_neg (by simpa using hj)]
    · right; right; rw [if_neg (by simpa using hj)]

theorem good_iff {m : ℕ} (x : Fin m → Fin 4 → Fin 3) :
    good x ↔ rowsOK x ∧ ∀ j : Fin 3, (PE x j ∨ PF x j) ∧ (PE x j ∨ PL x j) := by
  unfold good rowsOK rowOK
  apply and_congr
  · constructor
    · intro H i i' h; exact H i i' h.symm
    · intro H i i' h; exact H i i' h.symm
  · rw [pair_iff]
    apply forall_congr'; intro j
    rw [lex_fwd, lex_bwd]

open Classical in
theorem acc_sem (n : ℕ) (x : Fin (n + 1) → Fin 4 → Fin 3) :
    acc (sem n x) = if good x then 1 else 0 := by
  unfold acc sem
  rw [dec_enc]
  have hflag : ∀ j, (PE x j ∨ PF x j) → (flag x j ≠ 1 ↔ PE x j ∨ PL x j) := by
    intro j _
    unfold flag
    by_cases h1 : PE x j
    · simp [h1]
    · by_cases h2 : PL x j
      · simp [h1, h2]
      · simp [h1, h2]
  unfold semS
  by_cases ha : rowsOK x ∧ colsOK x
  · rw [if_pos ha]
    simp only [accS]
    by_cases hg : good x
    · rw [if_pos hg]
      have := ((good_iff x).mp hg).2
      rw [if_pos ⟨(hflag 0 (ha.2 0)).mpr (this 0).2, (hflag 1 (ha.2 1)).mpr (this 1).2,
        (hflag 2 (ha.2 2)).mpr (this 2).2⟩]
    · rw [if_neg hg, if_neg]
      intro h
      apply hg
      refine (good_iff x).mpr ⟨ha.1, fun j => ⟨ha.2 j, ?_⟩⟩
      fin_cases j
      · exact (hflag 0 (ha.2 0)).mp h.1
      · exact (hflag 1 (ha.2 1)).mp h.2.1
      · exact (hflag 2 (ha.2 2)).mp h.2.2
  · rw [if_neg ha, if_neg]
    · rfl
    · intro hg
      have := (good_iff x).mp hg
      exact ha ⟨this.1, fun j => (this.2 j).1⟩

theorem a_succ (n : ℕ) : a (n + 1) = ∑ k ∈ range 81, (W f 81)^[n] acc (ι k) := by
  unfold a
  rw [Finset.card_filter, ← sum_sem e sem f ι sem_zero sem_succ n acc]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [acc_sem]

/-! Kernel tables: live states with their live successors, and packed level vectors. -/

def B : ℕ := 26


def D : List (ℕ × List ℕ) := [(0, [0]), (40, [40]), (80, [80]), (120, [163, 164, 919, 920, 442, 443, 120]), (121, [164, 920, 443, 121]), (159, [163, 164, 919, 920, 442, 443, 121, 203, 946, 947, 1198, 1199, 877, 959, 478, 479, 400, 482, 159]), (160, [164, 920, 443, 203, 947, 1199, 959, 479, 482, 160]), (163, [163]), (164, [164]), (203, [203]), (279, [570, 490, 573, 574, 494, 1326, 1246, 1329, 1330, 1250, 279]), (283, [574, 494, 1330, 1250, 283]), (315, [570, 490, 573, 574, 494, 1326, 1246, 1329, 1330, 1250, 363, 283, 609, 610, 530, 1353, 1273, 1356, 1357, 1277, 1119, 1039, 1365, 1366, 1286, 315]), (319, [574, 494, 1330, 1250, 610, 530, 1357, 1277, 1366, 1286, 319]), (363, [406, 407, 571, 653, 573, 574, 575, 1162, 1163, 1327, 1409, 1329, 1330, 1331, 442, 443, 363]), (364, [407, 653, 574, 575, 1163, 1409, 1330, 1331, 443, 364]), (399, [406, 407, 571, 653, 573, 574, 575, 1162, 1163, 1327, 1409, 1329, 1330, 1331, 442, 443, 364, 446, 609, 610, 611, 1189, 1190, 1354, 1436, 1356, 1357, 1358, 1198, 1199, 1120, 1202, 1365, 1366, 1367, 478, 479, 399]), (400, [407, 653, 574, 575, 1163, 1409, 1330, 1331, 443, 446, 610, 611, 1190, 1436, 1357, 1358, 1199, 1202, 1366, 1367, 479, 400]), (406, [406]), (407, [407]), (442, [407, 652, 653, 574, 656, 1163, 1408, 1409, 1330, 1412, 442]), (443, [653, 656, 1409, 1412, 443]), (445, [407, 653, 574, 656, 1163, 1409, 1330, 1412, 443, 445]), (446, [656, 1412, 446]), (478, [407, 652, 653, 574, 656, 1163, 1408, 1409, 1330, 1412, 443, 445, 446, 610, 692, 1190, 1435, 1436, 1357, 1439, 1199, 1201, 1202, 1366, 1448, 478]), (479, [653, 656, 1409, 1412, 446, 692, 1436, 1439, 1202, 1448, 479]), (482, [656, 1412, 692, 1439, 1448, 482]), (490, [490]), (494, [494]), (530, [530]), (570, [649, 650, 570]), (571, [650, 571]), (573, [649, 650, 571, 653, 573]), (574, [650, 653, 574]), (575, [575]), (607, [650, 653, 574, 575, 1406, 1409, 1330, 1331, 443, 607]), (609, [649, 650, 571, 653, 574, 575, 1405, 1406, 1327, 1409, 1330, 1331, 442, 443, 607, 689, 609]), (610, [650, 653, 575, 1406, 1409, 1331, 443, 689, 610]), (611, [611]), (649, [649]), (650, [650]), (652, [650, 652]), (653, [653]), (656, [656]), (689, [656, 1412, 689]), (692, [692]), (756, [1710, 1551, 1471, 1719, 1803, 1723, 1563, 1564, 1484, 756]), (769, [1723, 1564, 1484, 769]), (783, [1710, 1551, 1471, 1719, 1803, 1723, 1563, 1564, 1484, 1008, 849, 769, 1746, 1830, 1750, 1590, 1591, 1511, 783]), (796, [1723, 1564, 1484, 1750, 1591, 1511, 796]), (849, [892, 893, 1873, 1874, 1552, 1634, 1882, 1883, 1803, 1804, 1886, 1563, 1564, 1565, 919, 920, 1171, 1172, 849]), (850, [893, 1874, 1634, 1883, 1804, 1886, 1564, 1565, 920, 1172, 850]), (876, [892, 893, 1873, 1874, 1552, 1634, 1882, 1883, 1803, 1804, 1886, 1563, 1564, 1565, 919, 920, 1171, 1172, 850, 932, 1909, 1910, 1830, 1831, 1913, 1590, 1591, 1592, 946, 947, 1198, 1199, 876]), (877, [893, 1874, 1634, 1883, 1804, 1886, 1564, 1565, 920, 1172, 932, 1910, 1831, 1913, 1591, 1592, 947, 1199, 877]), (892, [892]), (893, [893]), (919, [893, 1873, 1874, 1633, 1634, 1882, 1883, 1885, 1886, 1564, 1646, 919]), (920, [1874, 1634, 1883, 1886, 1646, 920]), (931, [893, 1874, 1634, 1883, 1885, 1886, 1564, 1646, 920, 1172, 931]), (932, [1886, 1646, 932]), (946, [893, 1873, 1874, 1633, 1634, 1882, 1883, 1885, 1886, 1564, 1646, 920, 1171, 1172, 931, 932, 1909, 1910, 1912, 1913, 1591, 1673, 946]), (947, [1874, 1634, 1883, 1886, 1646, 1172, 932, 1910, 1913, 1673, 947]), (959, [1886, 1646, 1913, 1673, 959]), (1008, [1299, 1219, 1302, 1303, 1223, 1794, 1714, 2040, 2041, 1961, 1719, 1803, 1723, 1806, 1807, 1727, 1326, 1246, 1329, 1330, 1250, 1008]), (1012, [1303, 1223, 2041, 1961, 1723, 1807, 1727, 1330, 1250, 1012]), (1035, [1299, 1219, 1302, 1303, 1223, 1794, 1714, 2040, 2041, 1961, 1719, 1803, 1723, 1806, 1807, 1727, 1326, 1246, 1329, 1330, 1250, 1092, 1012, 1338, 1339, 1259, 1746, 1830, 1750, 1833, 1834, 1754, 1353, 1273, 1356, 1357, 1277, 1035]), (1039, [1303, 1223, 2041, 1961, 1723, 1807, 1727, 1330, 1250, 1339, 1259, 1750, 1834, 1754, 1357, 1277, 1039]), (1092, [1135, 1136, 1300, 1382, 1302, 1303, 1304, 1873, 1874, 1795, 1877, 2040, 2041, 2042, 1882, 1883, 1803, 1804, 1886, 1806, 1807, 1808, 1162, 1163, 1327, 1409, 1329, 1330, 1331, 1171, 1172, 1092]), (1093, [1136, 1382, 1303, 1304, 1874, 1877, 2041, 2042, 1883, 1804, 1886, 1807, 1808, 1163, 1409, 1330, 1331, 1172, 1093]), (1119, [1135, 1136, 1300, 1382, 1302, 1303, 1304, 1873, 1874, 1795, 1877, 2040, 2041, 2042, 1882, 1883, 1803, 1804, 1886, 1806, 1807, 1808, 1162, 1163, 1327, 1409, 1329, 1330, 1331, 1171, 1172, 1093, 1175, 1338, 1339, 1340, 1909, 1910, 1830, 1831, 1913, 1833, 1834, 1835, 1189, 1190, 1354, 1436, 1356, 1357, 1358, 1198, 1199, 1119]), (1120, [1136, 1382, 1303, 1304, 1874, 1877, 2041, 2042, 1883, 1804, 1886, 1807, 1808, 1163, 1409, 1330, 1331, 1172, 1175, 1339, 1340, 1910, 1831, 1913, 1834, 1835, 1190, 1436, 1357, 1358, 1199, 1120]), (1135, [1135]), (1136, [1136]), (1162, [1136, 1381, 1382, 1303, 1385, 1873, 1874, 1876, 1877, 2041, 2123, 1882, 1883, 1885, 1886, 1807, 1889, 1162]), (1163, [1382, 1385, 1874, 1877, 2123, 1883, 1886, 1889, 1163]), (1171, [1136, 1381, 1382, 1303, 1385, 1874, 1876, 1877, 2041, 2123, 1882, 1883, 1885, 1886, 1807, 1889, 1163, 1408, 1409, 1330, 1412, 1171]), (1172, [1382, 1385, 1877, 2123, 1883, 1886, 1889, 1409, 1412, 1172]), (1174, [1136, 1382, 1303, 1385, 1874, 1877, 2041, 2123, 1883, 1885, 1886, 1807, 1889, 1163, 1409, 1330, 1412, 1172, 1174]), (1175, [1385, 2123, 1886, 1889, 1412, 1175]), (1189, [1136, 1381, 1382, 1303, 1385, 1873, 1874, 1876, 1877, 2041, 2123, 1882, 1883, 1885, 1886, 1807, 1889, 1163, 1408, 1409, 1330, 1412, 1171, 1172, 1174, 1175, 1339, 1421, 1909, 1910, 1912, 1913, 1834, 1916, 1189]), (1190, [1382, 1385, 1874, 1877, 2123, 1883, 1886, 1889, 1409, 1412, 1172, 1175, 1421, 1910, 1913, 1916, 1190]), (1198, [1136, 1381, 1382, 1303, 1385, 1874, 1876, 1877, 2041, 2123, 1882, 1883, 1885, 1886, 1807, 1889, 1163, 1408, 1409, 1330, 1412, 1172, 1174, 1175, 1339, 1421, 1909, 1910, 1912, 1913, 1834, 1916, 1190, 1435, 1436, 1357, 1439, 1198]), (1199, [1382, 1385, 1877, 2123, 1883, 1886, 1889, 1409, 1412, 1175, 1421, 1910, 1913, 1916, 1436, 1439, 1199]), (1201, [1136, 1382, 1303, 1385, 1874, 1877, 2041, 2123, 1883, 1885, 1886, 1807, 1889, 1163, 1409, 1330, 1412, 1172, 1175, 1339, 1421, 1910, 1912, 1913, 1834, 1916, 1190, 1436, 1357, 1439, 1199, 1201]), (1202, [1385, 2123, 1886, 1889, 1412, 1421, 1913, 1916, 1439, 1202]), (1219, [1219]), (1223, [1223]), (1246, [1303, 1223, 1957, 2041, 1961, 1723, 2050, 1970, 1246]), (1250, [1961, 1970, 1250]), (1255, [1303, 1223, 2041, 1961, 1723, 2050, 1970, 1330, 1250, 1255]), (1259, [1970, 1259]), (1273, [1303, 1223, 1957, 2041, 1961, 1723, 2050, 1970, 1330, 1250, 1255, 1339, 1259, 1750, 2077, 1997, 1273]), (1277, [1961, 1970, 1259, 1997, 1277]), (1286, [1970, 1997, 1286]), (1299, [1378, 1379, 1299]), (1300, [1379, 1300]), (1302, [1378, 1379, 1300, 1382, 1302]), (1303, [1379, 1382, 1303]), (1304, [1304]), (1326, [1378, 1379, 1300, 1382, 1302, 1303, 1304, 1873, 1874, 2037, 2038, 2120, 2040, 2041, 2042, 1882, 1883, 1803, 1804, 1886, 2049, 2050, 2051, 1405, 1406, 1326]), (1327, [1379, 1382, 1303, 1304, 1874, 2038, 2120, 2041, 2042, 1883, 1804, 1886, 2050, 2051, 1406, 1327]), (1329, [1378, 1379, 1300, 1382, 1303, 1304, 1873, 1874, 2038, 2120, 2040, 2041, 2042, 1882, 1883, 1804, 1886, 2049, 2050, 2051, 1405, 1406, 1327, 1409, 1329]), (1330, [1379, 1382, 1304, 1874, 2120, 2041, 2042, 1883, 1886, 2050, 2051, 1406, 1409, 1330]), (1331, [2042, 2051, 1331]), (1335, [1378, 1379, 1300, 1382, 1302, 1303, 1304, 1873, 1874, 2038, 2120, 2040, 2041, 2042, 1882, 1883, 1803, 1804, 1886, 2049, 2050, 2051, 1405, 1406, 1327, 1409, 1329, 1330, 1331, 1171, 1172, 1335]), (1336, [1379, 1382, 1303, 1304, 1874, 2120, 2041, 2042, 1883, 1804, 1886, 2050, 2051, 1406, 1409, 1330, 1331, 1172, 1336]), (1338, [1378, 1379, 1300, 1382, 1303, 1304, 1873, 1874, 2038, 2120, 2041, 2042, 1882, 1883, 1804, 1886, 2049, 2050, 2051, 1405, 1406, 1327, 1409, 1330, 1331, 1171, 1172, 1336, 1418, 1338]), (1339, [1379, 1382, 1304, 1874, 2120, 2042, 1883, 1886, 2050, 2051, 1406, 1409, 1331, 1172, 1418, 1339]), (1340, [2051, 1340]), (1353, [1378, 1379, 1300, 1382, 1302, 1303, 1304, 1873, 1874, 2037, 2038, 2120, 2040, 2041, 2042, 1882, 1883, 1803, 1804, 1886, 2049, 2050, 2051, 1405, 1406, 1327, 1409, 1329, 1330, 1331, 1171, 1172, 1335, 1336, 1418, 1338, 1339, 1340, 1909, 1910, 1830, 1831, 1913, 2076, 2077, 2078, 1432, 1433, 1353]), (1354, [1379, 1382, 1303, 1304, 1874, 2038, 2120, 2041, 2042, 1883, 1804, 1886, 2050, 2051, 1406, 1409, 1330, 1331, 1172, 1336, 1418, 1339, 1340, 1910, 1831, 1913, 2077, 2078, 1433, 1354]), (1356, [1378, 1379, 1300, 1382, 1303, 1304, 1873, 1874, 2038, 2120, 2040, 2041, 2042, 1882, 1883, 1804, 1886, 2049, 2050, 2051, 1405, 1406, 1327, 1409, 1330, 1331, 1171, 1172, 1336, 1418, 1338, 1339, 1340, 1909, 1910, 1831, 1913, 2076, 2077, 2078, 1432, 1433, 1354, 1436, 1356]), (1357, [1379, 1382, 1304, 1874, 2120, 2041, 2042, 1883, 1886, 2050, 2051, 1406, 1409, 1331, 1172, 1418, 1339, 1340, 1910, 1913, 2077, 2078, 1433, 1436, 1357]), (1358, [2042, 2051, 1340, 2078, 1358]), (1363, [1379, 1382, 1303, 1304, 1874, 2120, 2041, 2042, 1883, 1804, 1886, 2050, 2051, 1406, 1409, 1330, 1331, 1172, 1418, 1339, 1340, 1910, 1831, 1913, 2077, 2078, 1433, 1436, 1357, 1358, 1199, 1363]), (1365, [1378, 1379, 1300, 1382, 1303, 1304, 1873, 1874, 2038, 2120, 2041, 2042, 1882, 1883, 1804, 1886, 2049, 2050, 2051, 1405, 1406, 1327, 1409, 1330, 1331, 1171, 1172, 1336, 1418, 1339, 1340, 1909, 1910, 1831, 1913, 2076, 2077, 2078, 1432, 1433, 1354, 1436, 1357, 1358, 1198, 1199, 1363, 1445, 1365]), (1366, [1379, 1382, 1304, 1874, 2120, 2042, 1883, 1886, 2050, 2051, 1406, 1409, 1331, 1172, 1418, 1340, 1910, 1913, 2077, 2078, 1433, 1436, 1358, 1199, 1445, 1366]), (1367, [2051, 2078, 1367]), (1378, [1378]), (1379, [1379]), (1381, [1379, 1381]), (1382, [1382]), (1385, [1385]), (1405, [1379, 1381, 1382, 1303, 1385, 1873, 1874, 2119, 2120, 2041, 2123, 1882, 1883, 1885, 1886, 2050, 2132, 1405]), (1406, [1382, 1385, 1874, 2120, 2123, 1883, 1886, 2132, 1406]), (1408, [1379, 1382, 1303, 1385, 1874, 2119, 2120, 2041, 2123, 1883, 1885, 1886, 2050, 2132, 1406, 1408]), (1409, [1385, 2120, 2123, 1886, 2132, 1409]), (1412, [2123, 2132, 1412]), (1417, [1379, 1382, 1303, 1385, 1874, 2120, 2041, 2123, 1883, 1885, 1886, 2050, 2132, 1406, 1409, 1330, 1412, 1172, 1417]), (1418, [1385, 2123, 1886, 2132, 1412, 1418]), (1421, [2132, 1421]), (1432, [1379, 1381, 1382, 1303, 1385, 1873, 1874, 2119, 2120, 2041, 2123, 1882, 1883, 1885, 1886, 2050, 2132, 1406, 1408, 1409, 1330, 1412, 1171, 1172, 1417, 1418, 1339, 1421, 1909, 1910, 1912, 1913, 2077, 2159, 1432]), (1433, [1382, 1385, 1874, 2120, 2123, 1883, 1886, 2132, 1409, 1412, 1172, 1418, 1421, 1910, 1913, 2159, 1433]), (1435, [1379, 1382, 1303, 1385, 1874, 2119, 2120, 2041, 2123, 1883, 1885, 1886, 2050, 2132, 1406, 1409, 1330, 1412, 1172, 1417, 1418, 1339, 1421, 1910, 1912, 1913, 2077, 2159, 1433, 1435]), (1436, [1385, 2120, 2123, 1886, 2132, 1412, 1418, 1421, 1913, 2159, 1436]), (1439, [2123, 2132, 1421, 2159, 1439]), (1445, [1385, 2123, 1886, 2132, 1412, 1421, 1913, 2159, 1439, 1445]), (1448, [2132, 2159, 1448]), (1471, [1471]), (1484, [1484]), (1511, [1511]), (1551, [1621, 1622, 1873, 1874, 1551]), (1552, [1622, 1874, 1552]), (1563, [1621, 1622, 1873, 1874, 1552, 1634, 1882, 1883, 1804, 1886, 1563]), (1564, [1622, 1874, 1634, 1883, 1886, 1564]), (1565, [1565]), (1579, [1622, 1874, 1634, 1883, 1804, 1886, 1564, 1565, 920, 1901, 1579]), (1590, [1621, 1622, 1873, 1874, 1552, 1634, 1882, 1883, 1804, 1886, 1564, 1565, 919, 920, 1900, 1901, 1579, 1661, 1909, 1910, 1831, 1913, 1590]), (1591, [1622, 1874, 1634, 1883, 1886, 1565, 920, 1901, 1661, 1910, 1913, 1591]), (1592, [1592]), (1621, [1621]), (1622, [1622]), (1633, [1622, 1874, 1633]), (1634, [1634]), (1646, [1646]), (1661, [1886, 1646, 1661]), (1673, [1673]), (1710, [2028, 1948, 2031, 2032, 1952, 1710]), (1714, [2032, 1952, 1714]), (1719, [2028, 1948, 2031, 2032, 1952, 1794, 1714, 2040, 2041, 1961, 1719]), (1723, [2032, 1952, 2041, 1961, 1723]), (1727, [1727]), (1741, [2032, 1952, 2041, 1961, 1723, 1807, 1727, 1330, 1250, 1741]), (1746, [2028, 1948, 2031, 2032, 1952, 1794, 1714, 2040, 2041, 1961, 1803, 1723, 1806, 1807, 1727, 1326, 1246, 1329, 1330, 1250, 1821, 1741, 2067, 2068, 1988, 1746]), (1750, [2032, 1952, 2041, 1961, 1807, 1727, 1330, 1250, 2068, 1988, 1750]), (1754, [1754]), (1794, [1864, 1865, 2029, 2111, 2031, 2032, 2033, 1873, 1874, 1794]), (1795, [1865, 2111, 2032, 2033, 1874, 1795]), (1803, [1864, 1865, 2029, 2111, 2031, 2032, 2033, 1873, 1874, 1795, 1877, 2040, 2041, 2042, 1882, 1883, 1803]), (1804, [1865, 2111, 2032, 2033, 1874, 1877, 2041, 2042, 1883, 1804]), (1806, [1864, 1865, 2029, 2111, 2032, 2033, 1873, 1874, 1795, 1877, 2041, 2042, 1882, 1883, 1804, 1886, 1806]), (1807, [1865, 2111, 2033, 1874, 1877, 2042, 1883, 1886, 1807]), (1808, [1808]), (1821, [1864, 1865, 2029, 2111, 2031, 2032, 2033, 1873, 1874, 1795, 1877, 2040, 2041, 2042, 1882, 1883, 1803, 1804, 1886, 1806, 1807, 1808, 1162, 1163, 1327, 1409, 1329, 1330, 1331, 1900, 1901, 1821]), (1822, [1865, 2111, 2032, 2033, 1874, 1877, 2041, 2042, 1883, 1804, 1886, 1807, 1808, 1163, 1409, 1330, 1331, 1901, 1822]), (1830, [1864, 1865, 2029, 2111, 2031, 2032, 2033, 1873, 1874, 1795, 1877, 2040, 2041, 2042, 1882, 1883, 1804, 1886, 1806, 1807, 1808, 1162, 1163, 1327, 1409, 1329, 1330, 1331, 1900, 1901, 1822, 1904, 2067, 2068, 2069, 1909, 1910, 1830]), (1831, [1865, 2111, 2032, 2033, 1874, 1877, 2041, 2042, 1883, 1886, 1807, 1808, 1163, 1409, 1330, 1331, 1901, 1904, 2068, 2069, 1910, 1831]), (1833, [1864, 1865, 2029, 2111, 2032, 2033, 1873, 1874, 1795, 1877, 2041, 2042, 1882, 1883, 1804, 1886, 1807, 1808, 1162, 1163, 1327, 1409, 1330, 1331, 1900, 1901, 1822, 1904, 2068, 2069, 1909, 1910, 1831, 1913, 1833]), (1834, [1865, 2111, 2033, 1874, 1877, 2042, 1883, 1886, 1808, 1163, 1409, 1331, 1901, 1904, 2069, 1910, 1913, 1834]), (1835, [1835]), (1864, [1864]), (1865, [1865]), (1873, [1865, 2110, 2111, 2032, 2114, 1873]), (1874, [2111, 2114, 1874]), (1876, [1865, 2111, 2032, 2114, 1874, 1876]), (1877, [2114, 1877]), (1882, [1865, 2110, 2111, 2032, 2114, 1874, 1876, 1877, 2041, 2123, 1882]), (1883, [2111, 2114, 1877, 2123, 1883]), (1885, [1865, 2111, 2032, 2114, 1874, 1877, 2041, 2123, 1883, 1885]), (1886, [2114, 2123, 1886]), (1889, [1889]), (1900, [1865, 2110, 2111, 2032, 2114, 1874, 1876, 1877, 2041, 2123, 1882, 1883, 1885, 1886, 1807, 1889, 1163, 1408, 1409, 1330, 1412, 1900]), (1901, [2111, 2114, 1877, 2123, 1883, 1886, 1889, 1409, 1412, 1901]), (1903, [1865, 2111, 2032, 2114, 1874, 1877, 2041, 2123, 1883, 1885, 1886, 1807, 1889, 1163, 1409, 1330, 1412, 1901, 1903]), (1904, [2114, 2123, 1886, 1889, 1412, 1904]), (1909, [1865, 2110, 2111, 2032, 2114, 1874, 1876, 1877, 2041, 2123, 1883, 1885, 1886, 1807, 1889, 1163, 1408, 1409, 1330, 1412, 1901, 1903, 1904, 2068, 2150, 1909]), (1910, [2111, 2114, 1877, 2123, 1886, 1889, 1409, 1412, 1904, 2150, 1910]), (1912, [1865, 2111, 2032, 2114, 1874, 1877, 2041, 2123, 1883, 1886, 1807, 1889, 1163, 1409, 1330, 1412, 1901, 1904, 2068, 2150, 1910, 1912]), (1913, [2114, 2123, 1889, 1412, 2150, 1913]), (1916, [1916]), (1948, [1948]), (1952, [1952]), (1957, [2032, 1952, 1957]), (1961, [1961]), (1970, [1970]), (1988, [1970, 1988]), (1997, [1997]), (2028, [2107, 2108, 2028]), (2029, [2108, 2029]), (2031, [2107, 2108, 2029, 2111, 2031]), (2032, [2108, 2111, 2032]), (2033, [2033]), (2037, [2107, 2108, 2029, 2111, 2031, 2032, 2033, 1873, 1874, 2037]), (2038, [2108, 2111, 2032, 2033, 1874, 2038]), (2040, [2107, 2108, 2029, 2111, 2032, 2033, 1873, 1874, 2038, 2120, 2040]), (2041, [2108, 2111, 2033, 1874, 2120, 2041]), (2042, [2042]), (2049, [2107, 2108, 2029, 2111, 2032, 2033, 1873, 1874, 2038, 2120, 2041, 2042, 1882, 1883, 1804, 1886, 2049]), (2050, [2108, 2111, 2033, 1874, 2120, 2042, 1883, 1886, 2050]), (2051, [2051]), (2065, [2108, 2111, 2032, 2033, 1874, 2120, 2041, 2042, 1883, 1804, 1886, 2050, 2051, 1406, 1409, 1330, 1331, 1901, 2065]), (2067, [2107, 2108, 2029, 2111, 2032, 2033, 1873, 1874, 2038, 2120, 2041, 2042, 1882, 1883, 1804, 1886, 2049, 2050, 2051, 1405, 1406, 1327, 1409, 1330, 1331, 1900, 1901, 2065, 2147, 2067]), (2068, [2108, 2111, 2033, 1874, 2120, 2042, 1883, 1886, 2050, 2051, 1406, 1409, 1331, 1901, 2147, 2068]), (2069, [2051, 2069]), (2076, [2107, 2108, 2029, 2111, 2032, 2033, 1873, 1874, 2038, 2120, 2041, 2042, 1882, 1883, 1804, 1886, 2050, 2051, 1405, 1406, 1327, 1409, 1330, 1331, 1900, 1901, 2065, 2147, 2068, 2069, 1909, 1910, 1831, 1913, 2076]), (2077, [2108, 2111, 2033, 1874, 2120, 2042, 1883, 1886, 2051, 1406, 1409, 1331, 1901, 2147, 2069, 1910, 1913, 2077]), (2078, [2078]), (2107, [2107]), (2108, [2108]), (2110, [2108, 2110]), (2111, [2111]), (2114, [2114]), (2119, [2108, 2111, 2032, 2114, 1874, 2119]), (2120, [2114, 2120]), (2123, [2123]), (2132, [2132]), (2147, [2114, 2123, 1886, 2132, 1412, 2147]), (2150, [2132, 2150]), (2159, [2159])]

def T : ℕ → ℕ → ℕ
  | 0 => acc
  | j + 1 => fun s => ((((D.find? (·.1 == s)).map (·.2)).getD []).map (T j)).sum

def I0 : List ℕ := [0, 756, 279, 120, 40, 783, 1035, 876, 796, 315, 399, 319, 159, 160, 80]


set_option maxRecDepth 100000 in
theorem hD : ∀ p ∈ D, ((List.range 81).map (f p.1)).filter (fun t => t != 2187) = p.2 := by decide +kernel

set_option maxRecDepth 100000 in
theorem hcl : ∀ p ∈ D, ∀ t ∈ p.2, t ∈ D.map Prod.fst := by decide +kernel

set_option maxRecDepth 100000 in
theorem hfd : ∀ k < 81, f 2187 k = 2187 := by decide +kernel

set_option maxRecDepth 100000 in
theorem hI : ((List.range 81).map ι).filter (fun t => t != 2187) = I0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem hIcl : ∀ t ∈ I0, t ∈ D.map Prod.fst := by decide +kernel

theorem hacc : acc 2187 = 0 := by decide

set_option maxRecDepth 100000 in
theorem hT0 : ∀ p ∈ D, acc p.1 = T 0 p.1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem hT : ∀ j < 11, ∀ p ∈ D, (p.2.map (T j)).sum = T (j + 1) p.1 := by decide +kernel

theorem V_eq : ∀ j ≤ 11, ∀ p ∈ D, (W f 81)^[j] acc p.1 = T j p.1 :=
  iter_table f 81 2187 D hD hcl hfd acc hacc T hT0 11 hT

theorem sum_I0 (g : ℕ → ℕ) (hg : g 2187 = 0) : ∑ k ∈ range 81, g (ι k) = (I0.map g).sum := by
  rw [sum_range_list, ← hI, list_sum_filter _ _ _ hg, List.map_map]
  rfl

theorem a_list (m : ℕ) : a (m + 1) = (I0.map ((W f 81)^[m] acc)).sum := by
  rw [a_succ, sum_I0 _ (iter_dead f 81 2187 hfd acc hacc m)]

theorem a_val (m : ℕ) (hm : m ≤ 11) : a (m + 1) = (I0.map (T m)).sum := by
  rw [a_list]
  congr 1
  apply List.map_congr_left
  intro t ht
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (hIcl t ht)
  exact V_eq m hm q hq

theorem hv1 : a 1 = 3 := by
  rw [a_val 0 (by norm_num)]
  decide +kernel

theorem hv2 : a 2 = 27 := by
  rw [a_val 1 (by norm_num)]
  decide +kernel

theorem hv3 : a 3 = 395 := by
  rw [a_val 2 (by norm_num)]
  decide +kernel

theorem hv4 : a 4 = 4998 := by
  rw [a_val 3 (by norm_num)]
  decide +kernel

theorem hv5 : a 5 = 35390 := by
  rw [a_val 4 (by norm_num)]
  decide +kernel

theorem hv6 : a 6 = 167625 := by
  rw [a_val 5 (by norm_num)]
  decide +kernel

theorem hv7 : a 7 = 607919 := by
  rw [a_val 6 (by norm_num)]
  decide +kernel

theorem hv8 : a 8 = 1826778 := by
  rw [a_val 7 (by norm_num)]
  decide +kernel

theorem hv9 : a 9 = 4775228 := by
  rw [a_val 8 (by norm_num)]
  decide +kernel

theorem hv10 : a 10 = 11211034 := by
  rw [a_val 9 (by norm_num)]
  decide +kernel

theorem hv11 : a 11 = 24167306 := by
  rw [a_val 10 (by norm_num)]
  decide +kernel

theorem hv12 : a 12 = 48600665 := by
  rw [a_val 11 (by norm_num)]
  decide +kernel

def P : List (ℕ × ℕ) := [(1, 11), (55, 9), (330, 7), (462, 5), (165, 3), (11, 1)]
def Q : List (ℕ × ℕ) := [(11, 10), (165, 8), (462, 6), (330, 4), (55, 2), (1, 0)]

theorem lin_T (L : List (ℕ × ℕ)) (hL : ∀ q ∈ L, 0 + q.2 ≤ 11) (p : ℕ × List ℕ) (hp : p ∈ D) :
    lin (fun j => (W f 81)^[j] acc) L 0 p.1 = (L.map fun q => q.1 * T (0 + q.2) p.1).sum := by
  unfold lin
  congr 1
  apply List.map_congr_left
  intro q hq
  dsimp only
  rw [V_eq _ (hL q hq) p hp]

set_option maxRecDepth 100000 in
theorem base : ∀ p ∈ D, lin (fun j => (W f 81)^[j] acc) P 0 p.1 = lin (fun j => (W f 81)^[j] acc) Q 0 p.1 := by
  intro p hp
  rw [lin_T P (by decide) p hp, lin_T Q (by decide) p hp]
  revert p
  decide +kernel

theorem lin_dead (L : List (ℕ × ℕ)) (m : ℕ) : lin (fun j => (W f 81)^[j] acc) L m 2187 = 0 := by
  unfold lin
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
  dsimp only
  rw [iter_dead f 81 2187 hfd acc hacc, mul_zero]

theorem urec (m : ℕ) (hm : 0 ≤ m) :
    (P.map fun q => q.1 * a (m + q.2 + 1)).sum = (Q.map fun q => q.1 * a (m + q.2 + 1)).sum := by
  simp only [a_succ]
  rw [TMEngine2.lin_sum (fun j => (W f 81)^[j] acc) ι 81 P m, TMEngine2.lin_sum (fun j => (W f 81)^[j] acc) ι 81 Q m,
    sum_I0 _ (lin_dead P m), sum_I0 _ (lin_dead Q m)]
  congr 1
  apply List.map_congr_left
  intro t ht
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (hIcl t ht)
  exact rec_lift f 81 2187 D hD hcl hfd acc hacc P Q 0 base m hm q hq


theorem urecZ (m : ℕ) : (a (m + 12) : ℤ) = 11 * (a (m + 11) : ℤ) - 55 * (a (m + 10) : ℤ) + 165 * (a (m + 9) : ℤ) - 330 * (a (m + 8) : ℤ) + 462 * (a (m + 7) : ℤ) - 462 * (a (m + 6) : ℤ) + 330 * (a (m + 5) : ℤ) - 165 * (a (m + 4) : ℤ) + 55 * (a (m + 3) : ℤ) - 11 * (a (m + 2) : ℤ) + (a (m + 1) : ℤ) := by
  have hr := urec m (Nat.zero_le m)
  simp only [P, Q, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_assoc, Nat.reduceAdd, zero_add] at hr
  have := congrArg (fun t : ℕ => (t : ℤ)) hr
  push_cast at this
  linarith

end A201696P

theorem OMA.solution : type_of% @OMA.S_oeis_a201696.main := by
  open A201696P OMA.S_oeis_a201696 PowerSeries in
  refine ⟨?_, fun n hn => ?_⟩
  · set Fs := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) with hFs
    rw [show Fs * (1 - X) ^ 11 = Fs - 11 * (Fs * X ^ 1) + 55 * (Fs * X ^ 2) - 165 * (Fs * X ^ 3) + 330 * (Fs * X ^ 4) - 462 * (Fs * X ^ 5) + 462 * (Fs * X ^ 6) - 330 * (Fs * X ^ 7) + 165 * (Fs * X ^ 8) - 55 * (Fs * X ^ 9) + 11 * (Fs * X ^ 10) - (Fs * X ^ 11) by ring]
    rw [show (X * (3 - 6 * X + 263 * X ^ 2 + 1643 * X ^ 3 - 1328 * X ^ 4 - 4426 * X ^ 5 + 5086 * X ^ 6 - 1972 * X ^ 7 + 1789 * X ^ 8 - 1233 * X ^ 9 + 185 * X ^ 10) : PowerSeries ℚ) = 3 * X ^ 1 - 6 * X ^ 2 + 263 * X ^ 3 + 1643 * X ^ 4 - 1328 * X ^ 5 - 4426 * X ^ 6 + 5086 * X ^ 7 - 1972 * X ^ 8 + 1789 * X ^ 9 - 1233 * X ^ 10 + 185 * X ^ 11 by ring]
    rw [show (5086 : PowerSeries ℚ) = C (5086 : ℚ) from (map_ofNat C 5086).symm, show (4426 : PowerSeries ℚ) = C (4426 : ℚ) from (map_ofNat C 4426).symm, show (1972 : PowerSeries ℚ) = C (1972 : ℚ) from (map_ofNat C 1972).symm, show (1789 : PowerSeries ℚ) = C (1789 : ℚ) from (map_ofNat C 1789).symm, show (1643 : PowerSeries ℚ) = C (1643 : ℚ) from (map_ofNat C 1643).symm, show (1328 : PowerSeries ℚ) = C (1328 : ℚ) from (map_ofNat C 1328).symm, show (1233 : PowerSeries ℚ) = C (1233 : ℚ) from (map_ofNat C 1233).symm, show (462 : PowerSeries ℚ) = C (462 : ℚ) from (map_ofNat C 462).symm, show (330 : PowerSeries ℚ) = C (330 : ℚ) from (map_ofNat C 330).symm, show (263 : PowerSeries ℚ) = C (263 : ℚ) from (map_ofNat C 263).symm, show (185 : PowerSeries ℚ) = C (185 : ℚ) from (map_ofNat C 185).symm, show (165 : PowerSeries ℚ) = C (165 : ℚ) from (map_ofNat C 165).symm, show (55 : PowerSeries ℚ) = C (55 : ℚ) from (map_ofNat C 55).symm, show (11 : PowerSeries ℚ) = C (11 : ℚ) from (map_ofNat C 11).symm, show (6 : PowerSeries ℚ) = C (6 : ℚ) from (map_ofNat C 6).symm, show (3 : PowerSeries ℚ) = C (3 : ℚ) from (map_ofNat C 3).symm]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow]
    simp only [coeff_mul_X_pow', hFs, coeff_mk]
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ 12 ≤ n by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hbig
    · norm_num [hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12]
    · norm_num [hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12]
    · norm_num [hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12]
    · norm_num [hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12]
    · norm_num [hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12]
    · norm_num [hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12]
    · norm_num [hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12]
    · norm_num [hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12]
    · norm_num [hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12]
    · norm_num [hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12]
    · norm_num [hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12]
    · norm_num [hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 12 := ⟨n - 12, by omega⟩
      simp only [show m + 12 ≠ 0 by omega, show 1 ≤ m + 12 by omega, show m + 12 - 1 = m + 11 by omega, show m + 11 ≠ 0 by omega, show 2 ≤ m + 12 by omega, show m + 12 - 2 = m + 10 by omega, show m + 10 ≠ 0 by omega, show 3 ≤ m + 12 by omega, show m + 12 - 3 = m + 9 by omega, show m + 9 ≠ 0 by omega, show 4 ≤ m + 12 by omega, show m + 12 - 4 = m + 8 by omega, show m + 8 ≠ 0 by omega, show 5 ≤ m + 12 by omega, show m + 12 - 5 = m + 7 by omega, show m + 7 ≠ 0 by omega, show 6 ≤ m + 12 by omega, show m + 12 - 6 = m + 6 by omega, show m + 6 ≠ 0 by omega, show 7 ≤ m + 12 by omega, show m + 12 - 7 = m + 5 by omega, show m + 5 ≠ 0 by omega, show 8 ≤ m + 12 by omega, show m + 12 - 8 = m + 4 by omega, show m + 4 ≠ 0 by omega, show 9 ≤ m + 12 by omega, show m + 12 - 9 = m + 3 by omega, show m + 3 ≠ 0 by omega, show 10 ≤ m + 12 by omega, show m + 12 - 10 = m + 2 by omega, show m + 2 ≠ 0 by omega, show 11 ≤ m + 12 by omega, show m + 12 - 11 = m + 1 by omega, show m + 1 ≠ 0 by omega, show m + 12 ≠ 1 by omega, show m + 12 ≠ 2 by omega, show m + 12 ≠ 3 by omega, show m + 12 ≠ 4 by omega, show m + 12 ≠ 5 by omega, show m + 12 ≠ 6 by omega, show m + 12 ≠ 7 by omega, show m + 12 ≠ 8 by omega, show m + 12 ≠ 9 by omega, show m + 12 ≠ 10 by omega, show m + 12 ≠ 11 by omega, if_true, if_false]
      have h := urecZ (m + 0)
      simp only [add_assoc, Nat.reduceAdd, add_zero] at h
      have hq := congrArg (fun t : ℤ => (t : ℚ)) h
      push_cast at hq
      linarith
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 12 := ⟨n - 12, by omega⟩
    rw [show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega]
    exact urecZ m
