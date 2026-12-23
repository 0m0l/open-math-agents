import OMAStatements.S_oeis_a184065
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

namespace A184065P

open Finset TMEngine2 OMA.S_oeis_a184065

abbrev Row := Bool × Bool × Bool × Bool
abbrev Fl := Bool × Bool × Bool
abbrev St := Option (Option Row × Row × Fl)

def encR (r : Row) : ℕ := (r.1).toNat + 2 * (r.2.1).toNat + 4 * (r.2.2.1).toNat + 8 * (r.2.2.2).toNat
def encF (g : Fl) : ℕ := (g.1).toNat + 2 * (g.2.1).toNat + 4 * (g.2.2).toNat

def enc : St → ℕ
  | none => 2176
  | some (none, v, g) => encR v + 272 * encF g
  | some (some u, v, g) => encR v + 16 * (1 + encR u) + 272 * encF g

def decR (k : ℕ) : Row := (decide (k / 1 % 2 = 1), decide (k / 2 % 2 = 1), decide (k / 4 % 2 = 1), decide (k / 8 % 2 = 1))
def decF (k : ℕ) : Fl := (decide (k / 1 % 2 = 1), decide (k / 2 % 2 = 1), decide (k / 4 % 2 = 1))

def dec (s : ℕ) : St :=
  if s < 2176 then
    (if s / 16 % 17 = 0 then some (none, decR s, decF (s / 272))
     else some (some (decR (s / 16 % 17 - 1)), decR s, decF (s / 272)))
  else none

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 1000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem dec_enc : ∀ t : St, dec (enc t) = t := by decide +kernel

def vec (r : Row) : Fin 4 → Bool := ![r.1, r.2.1, r.2.2.1, r.2.2.2]

theorem vec_eq (c : Fin 4 → Bool) : vec (c 0, c 1, c 2, c 3) = c := by
  funext i; fin_cases i <;> rfl

def bsv (u v : Fin 4 → Bool) (j : Fin 3) : ℕ :=
  (u j.castSucc).toNat + (u j.succ).toNat + (v j.castSucc).toNat + (v j.succ).toNat

def close (p q : ℕ) : Prop := p ≤ q + 1 ∧ q ≤ p + 1

instance (p q : ℕ) : Decidable (close p q) := inferInstanceAs (Decidable (p ≤ q + 1 ∧ q ≤ p + 1))

def PairOK (u v : Fin 4 → Bool) : Prop :=
  List.ofFn u ≤ List.ofFn v ∧ ∀ j j' : Fin 3, j'.val = j.val + 1 → close (bsv u v j) (bsv u v j')

instance (u v : Fin 4 → Bool) : Decidable (PairOK u v) :=
  inferInstanceAs (Decidable (List.ofFn u ≤ List.ofFn v ∧
    ∀ j j' : Fin 3, j'.val = j.val + 1 → close (bsv u v j) (bsv u v j')))

def TriOK (u v w : Fin 4 → Bool) : Prop := ∀ j : Fin 3, close (bsv u v j) (bsv v w j)

instance (u v w : Fin 4 → Bool) : Decidable (TriOK u v w) :=
  inferInstanceAs (Decidable (∀ j : Fin 3, close (bsv u v j) (bsv v w j)))

def triP : Option Row → Row → Row → Prop
  | none, _, _ => True
  | some u, v, c => TriOK (vec u) (vec v) (vec c)

instance triPDec : ∀ p v c, Decidable (triP p v c)
  | none, _, _ => instDecidableTrue
  | some u, v, c => inferInstanceAs (Decidable (TriOK (vec u) (vec v) (vec c)))

def updC (f a b : Bool) : Option Bool :=
  if f = true then some true else if a = b then some false
  else if a = false ∧ b = true then some true else none

def updAll (fl : Fl) (c : Fin 4 → Bool) : Option Fl :=
  match updC fl.1 (c 0) (c 1), updC fl.2.1 (c 1) (c 2), updC fl.2.2 (c 2) (c 3) with
  | some g0, some g1, some g2 => some (g0, g1, g2)
  | _, _, _ => none

def step : St → Row → St
  | none, _ => none
  | some (p, v, fl), c =>
    if PairOK (vec v) (vec c) ∧ triP p v c then
      match updAll fl (vec c) with
      | some g => some (some v, c, g)
      | none => none
    else none

def start (c : Row) : St :=
  match updAll (false, false, false) (vec c) with
  | some g => some (none, c, g)
  | none => none

def f (s k : ℕ) : ℕ := enc (step (dec s) (decR k))
def ι (k : ℕ) : ℕ := enc (start (decR k))
def acc (s : ℕ) : ℕ := if s < 2176 then 1 else 0

def eR (c : Fin 4 → Bool) : Fin 16 := ⟨encR (c 0, c 1, c 2, c 3), by
  show (c 0).toNat + 2 * (c 1).toNat + 4 * (c 2).toNat + 8 * (c 3).toNat < 16
  have := Bool.toNat_le (c 0); have := Bool.toNat_le (c 1); have := Bool.toNat_le (c 2); have := Bool.toNat_le (c 3)
  omega⟩

theorem vec_decR_eR : ∀ c : Fin 4 → Bool, vec (decR (eR c)) = c := by decide +kernel
theorem eR_vec_decR : ∀ k : Fin 16, eR (vec (decR k)) = k := by decide +kernel

def e : (Fin 4 → Bool) ≃ Fin 16 where
  toFun := eR
  invFun k := vec (decR k)
  left_inv c := vec_decR_eR c
  right_inv k := eR_vec_decR k

theorem decR_eR : ∀ c : Fin 4 → Bool, decR (eR c) = (c 0, c 1, c 2, c 3) := by decide +kernel

theorem decR_e (c : Fin 4 → Bool) : decR (e c) = (c 0, c 1, c 2, c 3) := decR_eR c

/-! Lex order on lists with one more entry. -/

theorem lt_snoc (l1 l2 : List Bool) (h : l1.length = l2.length) (a b : Bool) :
    l1 ++ [a] < l2 ++ [b] ↔ l1 < l2 ∨ (l1 = l2 ∧ a < b) := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => simp [List.cons_lt_cons_iff, List.not_lt_nil]
    | cons y l2 => simp at h
  | cons x l1 ih =>
    cases l2 with
    | nil => simp at h
    | cons y l2 =>
      simp only [List.cons_append, List.cons_lt_cons_iff, List.cons.injEq]
      rw [ih l2 (by simpa using h)]
      tauto

theorem le_snoc (l1 l2 : List Bool) (h : l1.length = l2.length) (a b : Bool) :
    l1 ++ [a] ≤ l2 ++ [b] ↔ l1 < l2 ∨ (l1 = l2 ∧ a ≤ b) := by
  rw [le_iff_lt_or_eq, lt_snoc l1 l2 h, le_iff_lt_or_eq]
  constructor
  · rintro ((h1 | ⟨h1, h2⟩) | h3)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, Or.inl h2⟩
    · have := List.append_inj h3 h
      exact Or.inr ⟨this.1, Or.inr (by simpa using this.2)⟩
  · rintro (h1 | ⟨h1, h2 | h2⟩)
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (by rw [h1, h2])

/-! Column properties. -/

def colL {m : ℕ} (x : Fin m → Fin 4 → Bool) (j : Fin 4) : List Bool := List.ofFn (fun i => x i j)

def CL {m : ℕ} (x : Fin m → Fin 4 → Bool) (j : Fin 3) : Prop := colL x j.castSucc < colL x j.succ
def CLE {m : ℕ} (x : Fin m → Fin 4 → Bool) (j : Fin 3) : Prop := colL x j.castSucc ≤ colL x j.succ

instance {m : ℕ} (x : Fin m → Fin 4 → Bool) (j : Fin 3) : Decidable (CL x j) :=
  inferInstanceAs (Decidable (colL x j.castSucc < colL x j.succ))

theorem bool_nle (a b : Bool) (h1 : a ≠ b) (h2 : ¬ (a = false ∧ b = true)) : ¬ a ≤ b := by
  revert a b; decide

theorem colL_snoc {n : ℕ} (x : Fin (n + 2) → Fin 4 → Bool) (j : Fin 4) :
    colL x j = colL (Fin.init x) j ++ [x (Fin.last _) j] := by
  unfold colL
  rw [List.ofFn_succ', List.concat_eq_append]
  rfl

theorem CL_snoc {n : ℕ} (x : Fin (n + 2) → Fin 4 → Bool) (j : Fin 3) :
    CL x j ↔ CL (Fin.init x) j ∨ (colL (Fin.init x) j.castSucc = colL (Fin.init x) j.succ ∧
      x (Fin.last _) j.castSucc < x (Fin.last _) j.succ) := by
  unfold CL
  rw [colL_snoc, colL_snoc, lt_snoc _ _ (by simp [colL])]

theorem CLE_snoc {n : ℕ} (x : Fin (n + 2) → Fin 4 → Bool) (j : Fin 3) :
    CLE x j ↔ CL (Fin.init x) j ∨ (colL (Fin.init x) j.castSucc = colL (Fin.init x) j.succ ∧
      x (Fin.last _) j.castSucc ≤ x (Fin.last _) j.succ) := by
  unfold CLE CL
  rw [colL_snoc, colL_snoc, le_snoc _ _ (by simp [colL])]

theorem bool_lt (a b : Bool) : a < b ↔ a = false ∧ b = true := by
  cases a <;> cases b <;> decide

theorem upd_snoc {n : ℕ} (x : Fin (n + 2) → Fin 4 → Bool) (j : Fin 3) (hy : CLE (Fin.init x) j) :
    updC (decide (CL (Fin.init x) j)) (x (Fin.last _) j.castSucc) (x (Fin.last _) j.succ) =
      @ite _ (CLE x j) (Classical.propDecidable _) (some (decide (CL x j))) none := by
  have hL := CL_snoc x j
  have hLE := CLE_snoc x j
  have hy' : CL (Fin.init x) j ∨ colL (Fin.init x) j.castSucc = colL (Fin.init x) j.succ := by
    unfold CLE at hy; unfold CL; exact le_iff_lt_or_eq.mp hy
  set a := x (Fin.last _) j.castSucc
  set b := x (Fin.last _) j.succ
  unfold updC
  by_cases hc : CL (Fin.init x) j
  · rw [if_pos (by simpa using hc), if_pos (hLE.mpr (Or.inl hc))]
    simp [hL.mpr (Or.inl hc)]
  · have he := hy'.resolve_left hc
    rw [if_neg (by simpa using hc)]
    by_cases hab : a = b
    · rw [if_pos hab, if_pos (hLE.mpr (Or.inr ⟨he, le_of_eq hab⟩))]
      have : ¬ CL x j := by
        rw [hL]; rintro (h | ⟨_, h⟩)
        · exact hc h
        · rw [hab] at h; exact lt_irrefl _ h
      simp [this]
    · rw [if_neg hab]
      by_cases hlt : a = false ∧ b = true
      · have hlt' : a < b := (bool_lt a b).mpr hlt
        rw [if_pos hlt, if_pos (hLE.mpr (Or.inr ⟨he, le_of_lt hlt'⟩))]
        simp [hL.mpr (Or.inr ⟨he, hlt'⟩)]
      · rw [if_neg hlt, if_neg]
        rw [hLE]; rintro (h | ⟨_, h⟩)
        · exact hc h
        · exact bool_nle a b hab hlt h

/-! The array conditions in local form. -/

def Good' {m : ℕ} (x : Fin m → Fin 4 → Bool) : Prop :=
  (∀ i i' : Fin m, i'.val = i.val + 1 → PairOK (x i) (x i')) ∧
    (∀ i j l : Fin m, j.val = i.val + 1 → l.val = j.val + 1 → TriOK (x i) (x j) (x l)) ∧
    ∀ j : Fin 3, CLE x j

theorem CLE_init {n : ℕ} (x : Fin (n + 2) → Fin 4 → Bool) (j : Fin 3) (h : CLE x j) :
    CLE (Fin.init x) j := by
  rcases (CLE_snoc x j).mp h with h | ⟨h, _⟩
  · exact le_of_lt h
  · exact le_of_eq h

theorem Good_snoc {n : ℕ} (x : Fin (n + 2) → Fin 4 → Bool) :
    Good' x ↔ Good' (Fin.init x) ∧ PairOK (x (Fin.last n).castSucc) (x (Fin.last _)) ∧
      (∀ i j : Fin (n + 2), j.val = i.val + 1 → j.val = n → TriOK (x i) (x j) (x (Fin.last _))) ∧
      ∀ j : Fin 3, CLE x j := by
  unfold Good'
  rw [forall_pair_snoc (fun i i' => PairOK (x i) (x i')),
    forall_triple_snoc (fun i j l => TriOK (x i) (x j) (x l))]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
    exact ⟨⟨h1, h3, fun j => CLE_init x j (h5 j)⟩, h2, h4, h5⟩
  · rintro ⟨⟨h1, h3, _⟩, h2, h4, h5⟩
    exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩

open Classical in
noncomputable def semS : {n : ℕ} → (Fin (n + 1) → Fin 4 → Bool) → St
  | 0, x => if Good' x then some (none, (x 0 0, x 0 1, x 0 2, x 0 3), (decide (CL x 0), decide (CL x 1), decide (CL x 2))) else none
  | n + 1, x =>
    if Good' x then some (some (x (Fin.last n).castSucc 0, x (Fin.last n).castSucc 1, x (Fin.last n).castSucc 2, x (Fin.last n).castSucc 3), (x (Fin.last _) 0, x (Fin.last _) 1, x (Fin.last _) 2, x (Fin.last _) 3), (decide (CL x 0), decide (CL x 1), decide (CL x 2)))
    else none

noncomputable def sem (n : ℕ) (x : Fin (n + 1) → Fin 4 → Bool) : ℕ := enc (semS x)

theorem match_none (o0 : Option Bool) (o1 : Option Bool) (o2 : Option Bool) (p : Option Row) (c : Row) (h : o0 = none ∨ o1 = none ∨ o2 = none) :
    (match (match o0, o1, o2 with
      | some g0, some g1, some g2 => some (g0, g1, g2)
      | _, _, _ => none) with
      | some g => some (p, c, g)
      | none => (none : St)) = none := by
  rcases h with rfl | rfl | rfl <;> (try cases o0) <;> (try cases o1) <;> (try cases o2) <;> rfl

theorem tri_vec (v c u : Fin 4 → Bool) (r : Row) (hr : vec r = u) :
    TriOK (vec r) v c ↔ TriOK u v c := by rw [hr]

theorem allCLE {m : ℕ} (x : Fin m → Fin 4 → Bool) :
    (∀ j : Fin 3, CLE x j) ↔ CLE x 0 ∧ CLE x 1 ∧ CLE x 2 := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2⟩
  · intro h j; fin_cases j <;> simp_all

open Classical in
theorem semS_succ {n : ℕ} (x : Fin (n + 2) → Fin 4 → Bool) :
    semS x = step (semS (Fin.init x)) (x (Fin.last _) 0, x (Fin.last _) 1, x (Fin.last _) 2, x (Fin.last _) 3) := by
  cases n with
  | zero =>
    have hT : (∀ i j : Fin 2, j.val = i.val + 1 → j.val = 0 → TriOK (x i) (x j) (x (Fin.last _))) := by
      intro i j h1 h2; omega
    simp only [semS, step]
    by_cases hy : Good' (Fin.init x)
    · have key : Good' x ↔ PairOK (Fin.init x (Fin.last 0)) (x (Fin.last _)) ∧ CLE x 0 ∧ CLE x 1 ∧ CLE x 2 := by
        rw [Good_snoc, ← allCLE]; tauto
      rw [if_pos hy]
      have u0 := upd_snoc x 0 (hy.2.2 0)
      have u1 := upd_snoc x 1 (hy.2.2 1)
      have u2 := upd_snoc x 2 (hy.2.2 2)
      simp only [show (((0 : Fin 3).castSucc : Fin 4)) = 0 from rfl, show (((0 : Fin 3).succ : Fin 4)) = 1 from rfl, show (((1 : Fin 3).castSucc : Fin 4)) = 1 from rfl, show (((1 : Fin 3).succ : Fin 4)) = 2 from rfl, show (((2 : Fin 3).castSucc : Fin 4)) = 2 from rfl, show (((2 : Fin 3).succ : Fin 4)) = 3 from rfl] at u0 u1 u2
      simp only [vec_eq, triP, and_true, updAll, u0, u1, u2]
      split_ifs <;> simp_all <;> simp [Fin.init]
    · rw [if_neg hy, if_neg (fun h => hy ((Good_snoc x).mp h).1)]
  | succ m =>
    have hT : (∀ i j : Fin (m + 3), j.val = i.val + 1 → j.val = m + 1 → TriOK (x i) (x j) (x (Fin.last _))) ↔
        TriOK (x ⟨m, by omega⟩) (x ⟨m + 1, by omega⟩) (x (Fin.last _)) := by
      constructor
      · intro H; exact H _ _ rfl rfl
      · intro H i j h1 h2
        obtain ⟨i, hi⟩ := i
        obtain ⟨j, hj⟩ := j
        simp only at h1 h2
        subst h2
        obtain rfl : i = m := by omega
        exact H
    simp only [semS, step]
    by_cases hy : Good' (Fin.init x)
    · have key : Good' x ↔ (PairOK (Fin.init x (Fin.last (m + 1))) (x (Fin.last _)) ∧
          TriOK (Fin.init x (Fin.last m).castSucc) (Fin.init x (Fin.last (m + 1))) (x (Fin.last _))) ∧
          CLE x 0 ∧ CLE x 1 ∧ CLE x 2 := by
        rw [Good_snoc, ← allCLE]
        constructor
        · rintro ⟨_, h2, h3, h4⟩; exact ⟨⟨h2, hT.mp h3⟩, h4⟩
        · rintro ⟨⟨h2, h3⟩, h4⟩; exact ⟨hy, h2, hT.mpr h3, h4⟩
      rw [if_pos hy]
      have u0 := upd_snoc x 0 (hy.2.2 0)
      have u1 := upd_snoc x 1 (hy.2.2 1)
      have u2 := upd_snoc x 2 (hy.2.2 2)
      simp only [show (((0 : Fin 3).castSucc : Fin 4)) = 0 from rfl, show (((0 : Fin 3).succ : Fin 4)) = 1 from rfl, show (((1 : Fin 3).castSucc : Fin 4)) = 1 from rfl, show (((1 : Fin 3).succ : Fin 4)) = 2 from rfl, show (((2 : Fin 3).castSucc : Fin 4)) = 2 from rfl, show (((2 : Fin 3).succ : Fin 4)) = 3 from rfl] at u0 u1 u2
      simp only [vec_eq, triP, updAll, u0, u1, u2]
      split_ifs <;> simp_all <;> simp [Fin.init]
    · rw [if_neg hy, if_neg (fun h => hy ((Good_snoc x).mp h).1)]

theorem sem_succ (n : ℕ) (x : Fin (n + 2) → Fin 4 → Bool) :
    sem (n + 1) x = f (sem n (Fin.init x)) (e (x (Fin.last _))) := by
  unfold sem f
  rw [dec_enc, decR_e, semS_succ]

theorem singles : ∀ a b : Bool, ([a] < [b] ↔ a < b) ∧ ([a] ≤ [b] ↔ a ≤ b) := by decide

theorem colL_one (x : Fin 1 → Fin 4 → Bool) (j : Fin 4) : colL x j = [x 0 j] := by
  simp [colL]

theorem upd_one (x : Fin 1 → Fin 4 → Bool) (j : Fin 3) :
    updC false (x 0 j.castSucc) (x 0 j.succ) =
      @ite _ (CLE x j) (Classical.propDecidable _) (some (decide (CL x j))) none := by
  have hL : CL x j ↔ x 0 j.castSucc < x 0 j.succ := by
    unfold CL; rw [colL_one, colL_one]; exact (singles _ _).1
  have hLE : CLE x j ↔ x 0 j.castSucc ≤ x 0 j.succ := by
    unfold CLE; rw [colL_one, colL_one]; exact (singles _ _).2
  have key : ∀ a b : Bool, updC false a b =
      @ite _ (a ≤ b) (Classical.propDecidable _) (some (decide (a < b))) none := by
    intro a b; cases a <;> cases b <;> simp [updC]
  rw [key]
  by_cases h : x 0 j.castSucc ≤ x 0 j.succ
  · rw [if_pos h, if_pos (hLE.mpr h)]
    congr 2
    exact propext hL.symm
  · rw [if_neg h, if_neg (fun h' => h (hLE.mp h'))]

open Classical in
theorem sem_zero (x : Fin 1 → Fin 4 → Bool) : sem 0 x = ι (e (x 0)) := by
  unfold sem ι
  rw [decR_e]
  congr 1
  have hg : Good' x ↔ ∀ j : Fin 3, CLE x j := by
    unfold Good'
    constructor
    · exact fun h => h.2.2
    · intro h
      refine ⟨fun i i' hh => ?_, fun i j l h1 h2 => ?_, h⟩
      · have := i.isLt; have := i'.isLt; omega
      · have := i.isLt; have := j.isLt; omega
  have u0 := upd_one x 0
  have u1 := upd_one x 1
  have u2 := upd_one x 2
  simp only [show (((0 : Fin 3).castSucc : Fin 4)) = 0 from rfl, show (((0 : Fin 3).succ : Fin 4)) = 1 from rfl, show (((1 : Fin 3).castSucc : Fin 4)) = 1 from rfl, show (((1 : Fin 3).succ : Fin 4)) = 2 from rfl, show (((2 : Fin 3).castSucc : Fin 4)) = 2 from rfl, show (((2 : Fin 3).succ : Fin 4)) = 3 from rfl] at u0 u1 u2
  simp only [semS, start, updAll, vec_eq]
  rw [u0, u1, u2]
  by_cases hc : ∀ j : Fin 3, CLE x j
  · rw [if_pos (hg.mpr hc), if_pos (hc 0), if_pos (hc 1), if_pos (hc 2)]
  · rw [if_neg (fun h => hc (hg.mp h))]
    symm
    apply match_none
    push_neg at hc
    obtain ⟨j, hj⟩ := hc
    fin_cases j
    · left; rw [if_neg (by simpa using hj)]
    · right; left; rw [if_neg (by simpa using hj)]
    · right; right; rw [if_neg (by simpa using hj)]

/-! The statement's conditions in local form. -/

theorem fin_pair_iff {n : ℕ} (P : Fin (n + 1) → Fin (n + 1) → Prop) :
    (∀ i : Fin n, P i.castSucc i.succ) ↔ ∀ i i' : Fin (n + 1), i'.val = i.val + 1 → P i i' := by
  constructor
  · intro H i i' h
    have hk : i.val < n := by have := i'.isLt; omega
    have e1 : i = (⟨i.val, hk⟩ : Fin n).castSucc := Fin.ext rfl
    have e2 : i' = (⟨i.val, hk⟩ : Fin n).succ := Fin.ext (by simp; omega)
    rw [e1, e2]; exact H _
  · intro H i; exact H _ _ (by simp)

theorem fin_triple_iff {n : ℕ} (Q : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Prop) :
    (∀ i i' : Fin n, i'.val = i.val + 1 → Q i.castSucc i.succ i'.succ) ↔
      ∀ a b c : Fin (n + 1), b.val = a.val + 1 → c.val = b.val + 1 → Q a b c := by
  constructor
  · intro H a b c h1 h2
    have hk : a.val < n := by have := c.isLt; omega
    have hk' : b.val < n := by have := c.isLt; omega
    have e1 : a = (⟨a.val, hk⟩ : Fin n).castSucc := Fin.ext rfl
    have e2 : b = (⟨a.val, hk⟩ : Fin n).succ := Fin.ext (by simp; omega)
    have e3 : c = (⟨b.val, hk'⟩ : Fin n).succ := Fin.ext (by simp; omega)
    rw [e1, e2, e3]; exact H _ _ (by simp; omega)
  · intro H i i' h; exact H _ _ _ (by simp) (by simp; omega)

theorem valid_iff {n : ℕ} (A : Fin (n + 1) → Fin 4 → Bool) : IsValid A ↔ Good' A := by
  have hsm : SmoothSubblocks A ↔
      (∀ i : Fin n, ∀ j j' : Fin 3, j'.val = j.val + 1 →
        close (bsv (A i.castSucc) (A i.succ) j) (bsv (A i.castSucc) (A i.succ) j')) ∧
      (∀ i i' : Fin n, i'.val = i.val + 1 → ∀ j : Fin 3,
        close (bsv (A i.castSucc) (A i.succ) j) (bsv (A i'.castSucc) (A i'.succ) j)) := by
    unfold SmoothSubblocks Neighbors
    constructor
    · intro H
      exact ⟨fun i j j' h => H (i, j) (i, j') (Or.inl ⟨rfl, h.symm⟩),
        fun i i' h j => H (i, j) (i', j) (Or.inr ⟨h.symm, rfl⟩)⟩
    · rintro ⟨Hh, Hv⟩ ⟨i, j⟩ ⟨i', j'⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · simp only at h1 h2; subst h1; exact Hh i j j' h2.symm
      · simp only at h1 h2; subst h2; exact Hv i i' h1.symm j
  have hcast : ∀ i i' : Fin n, i'.val = i.val + 1 → i'.castSucc = i.succ := fun i i' h => Fin.ext (by simp; omega)
  unfold IsValid Good' RowsNondecreasing ColsNondecreasing
  rw [hsm, ← fin_pair_iff (fun i i' => PairOK (A i) (A i')),
    ← fin_triple_iff (fun a b c => TriOK (A a) (A b) (A c))]
  unfold PairOK TriOK
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun i => ⟨h1 i, h3 i⟩, fun i i' h j => ?_, h2⟩
    have := h4 i i' h j
    rw [hcast i i' h] at this
    exact this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i => (h1 i).1, h3, fun i => (h1 i).2, fun i i' h j => ?_⟩
    rw [hcast i i' h]
    exact h2 i i' h j

theorem enc_some_lt : ∀ t : Option Row × Row × Fl, enc (some t) < 2176 := by decide +kernel

open Classical in
theorem acc_sem (n : ℕ) (x : Fin (n + 1) → Fin 4 → Bool) :
    acc (sem n x) = if IsValid x then 1 else 0 := by
  unfold acc sem
  rw [propext (valid_iff x)]
  by_cases hg : Good' x
  · cases n with
    | zero => simp only [semS, hg, if_true]; rw [if_pos (enc_some_lt _)]
    | succ n => simp only [semS, hg, if_true]; rw [if_pos (enc_some_lt _)]
  · cases n with
    | zero => simp only [semS, hg, if_false]; decide
    | succ n => simp only [semS, hg, if_false]; decide

theorem a_eq (n : ℕ) : a n = ∑ k ∈ range 16, (W f 16)^[n] acc (ι k) := by
  classical
  unfold a
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
    ← sum_sem e sem f ι sem_zero sem_succ n acc]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [acc_sem]
  try congr 1

/-! Kernel tables: live states with their live successors, and packed level vectors. -/

def B : ℕ := 16


def D : List (ℕ × List ℕ) := [(0, [16, 1112, 572, 302, 31]), (15, [271]), (16, [16, 1112]), (31, []), (271, [271]), (286, [513, 1609, 1069, 527]), (302, [513, 1609]), (319, []), (513, [861, 319]), (527, [543]), (543, [543]), (556, [1026, 755, 2122, 1851, 767]), (572, [1026, 2122]), (755, []), (767, []), (861, [1043, 2139]), (863, []), (877, [1043, 2139]), (878, [1057, 1059, 2153, 2155]), (895, []), (1026, [1961, 1962, 877, 878]), (1043, [895]), (1055, [1087]), (1057, [861, 863]), (1059, [895]), (1069, [2139, 1055]), (1087, [1087]), (1096, [1780, 1510, 1239, 1518, 1247]), (1112, [1780]), (1239, []), (1247, []), (1399, []), (1407, []), (1473, [1941, 1399, 1949, 1407]), (1481, [2069, 1527, 1535]), (1510, [1473, 2021, 1481, 2029]), (1518, [1601, 2149, 1609, 2157]), (1527, []), (1535, []), (1601, [1941, 1399, 1949, 1407]), (1609, [2069, 1527, 1535]), (1780, [1986, 1994]), (1851, []), (1941, [2003, 2005, 2011]), (1943, []), (1949, [2131, 2139]), (1951, []), (1953, [1941, 1943]), (1957, [2003, 2005, 2007, 2011]), (1961, [2069, 2071]), (1962, [2081, 2083, 2085, 2086, 2087, 2089, 2090, 2091]), (1965, [2131, 2135, 2139]), (1966, [2145, 2147, 2149, 2151, 2153, 2155]), (1983, []), (1986, [1953, 1957, 1961, 1962, 1965, 1966]), (1994, [2081, 2085, 2086, 2089, 2090, 2093, 2094]), (2003, [1983]), (2005, [2003, 2005, 2007, 2011, 2013, 2015]), (2007, [2047]), (2011, [2103, 2111]), (2013, [2131, 2135, 2139, 2143]), (2015, [2175]), (2017, [1941, 1943, 1949, 1951]), (2021, [2003, 2005, 2007, 2011, 2013, 2015]), (2025, [2069, 2071, 2079]), (2027, [2103, 2111]), (2029, [2131, 2135, 2139, 2143]), (2031, [2175]), (2047, [2175]), (2069, [2003, 2005, 2011, 2013]), (2071, []), (2079, []), (2081, [1941, 1943, 1949, 1951]), (2083, [1983]), (2085, [2003, 2005, 2007, 2011, 2013, 2015]), (2086, [2017, 2021, 2025, 2027, 2029, 2031]), (2087, [2047]), (2089, [2069, 2071, 2079]), (2090, [2081, 2083, 2085, 2086, 2087, 2089, 2090, 2091, 2093, 2094, 2095]), (2091, [2103, 2111]), (2093, [2131, 2135, 2139, 2143]), (2094, [2145, 2147, 2149, 2151, 2153, 2155, 2157, 2159]), (2095, [2175]), (2103, [2047]), (2111, [2175]), (2122, [2085, 2086, 2089, 2090, 2093, 2094]), (2131, [1983]), (2135, [2047]), (2139, [2103, 2111]), (2143, [2175]), (2145, [1941, 1943, 1949, 1951]), (2147, [1983]), (2149, [2005, 2007, 2011, 2013, 2015]), (2151, [2047]), (2153, [2069, 2071, 2079]), (2155, [2103, 2111]), (2157, [2135, 2139, 2143]), (2159, [2175]), (2175, [2175])]

def T : ℕ → ℕ → ℕ
  | 0 => acc
  | j + 1 => fun s => ((((D.find? (·.1 == s)).map (·.2)).getD []).map (T j)).sum

def I0 : List ℕ := [0, 1096, 556, 286, 15]


set_option maxRecDepth 100000 in
theorem hD : ∀ p ∈ D, ((List.range 16).map (f p.1)).filter (fun t => t != 2176) = p.2 := by decide +kernel

set_option maxRecDepth 100000 in
theorem hcl : ∀ p ∈ D, ∀ t ∈ p.2, t ∈ D.map Prod.fst := by decide +kernel

set_option maxRecDepth 100000 in
theorem hfd : ∀ k < 16, f 2176 k = 2176 := by decide +kernel

set_option maxRecDepth 100000 in
theorem hI : ((List.range 16).map ι).filter (fun t => t != 2176) = I0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem hIcl : ∀ t ∈ I0, t ∈ D.map Prod.fst := by decide +kernel

theorem hacc : acc 2176 = 0 := by decide

set_option maxRecDepth 100000 in
theorem hT0 : ∀ p ∈ D, acc p.1 = T 0 p.1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem hT : ∀ j < 14, ∀ p ∈ D, (p.2.map (T j)).sum = T (j + 1) p.1 := by decide +kernel

theorem V_eq : ∀ j ≤ 14, ∀ p ∈ D, (W f 16)^[j] acc p.1 = T j p.1 :=
  iter_table f 16 2176 D hD hcl hfd acc hacc T hT0 14 hT

theorem sum_I0 (g : ℕ → ℕ) (hg : g 2176 = 0) : ∑ k ∈ range 16, g (ι k) = (I0.map g).sum := by
  rw [sum_range_list, ← hI, list_sum_filter _ _ _ hg, List.map_map]
  rfl

theorem a_list (m : ℕ) : a m = (I0.map ((W f 16)^[m] acc)).sum := by
  rw [a_eq, sum_I0 _ (iter_dead f 16 2176 hfd acc hacc m)]

theorem a_val (m : ℕ) (hm : m ≤ 14) : a m = (I0.map (T m)).sum := by
  rw [a_list]
  congr 1
  apply List.map_congr_left
  intro t ht
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (hIcl t ht)
  exact V_eq m hm q hq

theorem hv1 : a 1 = 20 := by
  rw [a_val 1 (by norm_num)]
  decide +kernel

theorem hv2 : a 2 = 36 := by
  rw [a_val 2 (by norm_num)]
  decide +kernel

theorem hv3 : a 3 = 130 := by
  rw [a_val 3 (by norm_num)]
  decide +kernel

theorem hv4 : a 4 = 382 := by
  rw [a_val 4 (by norm_num)]
  decide +kernel

theorem hv5 : a 5 = 924 := by
  rw [a_val 5 (by norm_num)]
  decide +kernel

theorem hv6 : a 6 = 1884 := by
  rw [a_val 6 (by norm_num)]
  decide +kernel

theorem hv7 : a 7 = 3463 := by
  rw [a_val 7 (by norm_num)]
  decide +kernel

theorem hv8 : a 8 = 5800 := by
  rw [a_val 8 (by norm_num)]
  decide +kernel

theorem hv9 : a 9 = 9065 := by
  rw [a_val 9 (by norm_num)]
  decide +kernel

theorem hv10 : a 10 = 13397 := by
  rw [a_val 10 (by norm_num)]
  decide +kernel

theorem hv11 : a 11 = 18940 := by
  rw [a_val 11 (by norm_num)]
  decide +kernel

theorem hv12 : a 12 = 25837 := by
  rw [a_val 12 (by norm_num)]
  decide +kernel

theorem hv13 : a 13 = 34232 := by
  rw [a_val 13 (by norm_num)]
  decide +kernel

theorem hv14 : a 14 = 44269 := by
  rw [a_val 14 (by norm_num)]
  decide +kernel

def P : List (ℕ × ℕ) := [(1, 4), (6, 2), (1, 0)]
def Q : List (ℕ × ℕ) := [(4, 3), (4, 1)]

theorem lin_T (L : List (ℕ × ℕ)) (hL : ∀ q ∈ L, 10 + q.2 ≤ 14) (p : ℕ × List ℕ) (hp : p ∈ D) :
    lin (fun j => (W f 16)^[j] acc) L 10 p.1 = (L.map fun q => q.1 * T (10 + q.2) p.1).sum := by
  unfold lin
  congr 1
  apply List.map_congr_left
  intro q hq
  dsimp only
  rw [V_eq _ (hL q hq) p hp]

set_option maxRecDepth 100000 in
theorem base : ∀ p ∈ D, lin (fun j => (W f 16)^[j] acc) P 10 p.1 = lin (fun j => (W f 16)^[j] acc) Q 10 p.1 := by
  intro p hp
  rw [lin_T P (by decide) p hp, lin_T Q (by decide) p hp]
  revert p
  decide +kernel

theorem lin_dead (L : List (ℕ × ℕ)) (m : ℕ) : lin (fun j => (W f 16)^[j] acc) L m 2176 = 0 := by
  unfold lin
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
  dsimp only
  rw [iter_dead f 16 2176 hfd acc hacc, mul_zero]

theorem urec (m : ℕ) (hm : 10 ≤ m) :
    (P.map fun q => q.1 * a (m + q.2)).sum = (Q.map fun q => q.1 * a (m + q.2)).sum := by
  simp only [a_eq]
  rw [TMEngine2.lin_sum (fun j => (W f 16)^[j] acc) ι 16 P m, TMEngine2.lin_sum (fun j => (W f 16)^[j] acc) ι 16 Q m,
    sum_I0 _ (lin_dead P m), sum_I0 _ (lin_dead Q m)]
  congr 1
  apply List.map_congr_left
  intro t ht
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (hIcl t ht)
  exact rec_lift f 16 2176 D hD hcl hfd acc hacc P Q 10 base m hm q hq


theorem urecZ (m : ℕ) (hm : 10 ≤ m) :
    (a (m + 4) : ℤ) = 4 * a (m + 3) - 6 * a (m + 2) + 4 * a (m + 1) - a m := by
  have hr := urec m hm
  simp only [P, Q, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_assoc, Nat.reduceAdd, add_zero] at hr
  have := congrArg (fun t : ℕ => (t : ℤ)) hr
  push_cast at this
  linarith

theorem closedZ (n : ℕ) (hn : 10 ≤ n) : (a n : ℤ) = 757 + 14 * ((n : ℕ) : ℤ) - 115 * ((n : ℕ) : ℤ) ^ 2 + 24 * ((n : ℕ) : ℤ) ^ 3 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases (show n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ 14 ≤ n by omega) with rfl | rfl | rfl | rfl | hbig
    · rw [hv10]; norm_num
    · rw [hv11]; norm_num
    · rw [hv12]; norm_num
    · rw [hv13]; norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      rw [urecZ m (by omega)]
      have h3 := ih (m + 3) (by omega) (by omega)
      have h2 := ih (m + 2) (by omega) (by omega)
      have h1 := ih (m + 1) (by omega) (by omega)
      have h0 := ih m (by omega) (by omega)
      push_cast at h3 h2 h1 h0 ⊢
      linear_combination 4 * h3 - 6 * h2 + 4 * h1 - h0

end A184065P

theorem OMA.solution : type_of% @OMA.S_oeis_a184065.main := by
  open A184065P OMA.S_oeis_a184065 PowerSeries in
  refine ⟨?_, fun n hn => closedZ n (by omega), fun n hn => ?_⟩
  · set Fs := PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) with hFs
    rw [show Fs * (1 - X) ^ 4 = Fs - 4 * (Fs * X ^ 1) + 6 * (Fs * X ^ 2) - 4 * (Fs * X ^ 3) + (Fs * X ^ 4) by ring]
    rw [show (X * (20 - 44 * X + 106 * X ^ 2 - 2 * X ^ 3 + 52 * X ^ 4 - 4 * X ^ 5 + 73 * X ^ 6 - 62 * X ^ 7 + 31 * X ^ 8 - 31 * X ^ 9 + 5 * X ^ 10 - X ^ 11 + X ^ 12) : PowerSeries ℤ) = 20 * X ^ 1 - 44 * X ^ 2 + 106 * X ^ 3 - 2 * X ^ 4 + 52 * X ^ 5 - 4 * X ^ 6 + 73 * X ^ 7 - 62 * X ^ 8 + 31 * X ^ 9 - 31 * X ^ 10 + 5 * X ^ 11 - X ^ 12 + X ^ 13 by ring]
    rw [show (106 : PowerSeries ℤ) = C (106 : ℤ) from (map_ofNat C 106).symm, show (73 : PowerSeries ℤ) = C (73 : ℤ) from (map_ofNat C 73).symm, show (62 : PowerSeries ℤ) = C (62 : ℤ) from (map_ofNat C 62).symm, show (52 : PowerSeries ℤ) = C (52 : ℤ) from (map_ofNat C 52).symm, show (44 : PowerSeries ℤ) = C (44 : ℤ) from (map_ofNat C 44).symm, show (31 : PowerSeries ℤ) = C (31 : ℤ) from (map_ofNat C 31).symm, show (20 : PowerSeries ℤ) = C (20 : ℤ) from (map_ofNat C 20).symm, show (6 : PowerSeries ℤ) = C (6 : ℤ) from (map_ofNat C 6).symm, show (5 : PowerSeries ℤ) = C (5 : ℤ) from (map_ofNat C 5).symm, show (4 : PowerSeries ℤ) = C (4 : ℤ) from (map_ofNat C 4).symm, show (2 : PowerSeries ℤ) = C (2 : ℤ) from (map_ofNat C 2).symm]
    ext n
    simp only [map_add, map_sub, map_neg, coeff_C_mul, coeff_X_pow]
    simp only [coeff_mul_X_pow', hFs, coeff_mk]
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ 14 ≤ n by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hbig
    · norm_num [hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14]
    · norm_num [hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14]
    · norm_num [hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14]
    · norm_num [hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14]
    · norm_num [hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14]
    · norm_num [hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14]
    · norm_num [hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14]
    · norm_num [hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14]
    · norm_num [hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14]
    · norm_num [hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14]
    · norm_num [hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14]
    · norm_num [hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14]
    · norm_num [hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14]
    · norm_num [hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 14 := ⟨n - 14, by omega⟩
      simp only [show m + 14 ≠ 0 by omega, show 1 ≤ m + 14 by omega, show m + 14 - 1 = m + 13 by omega, show m + 13 ≠ 0 by omega, show 2 ≤ m + 14 by omega, show m + 14 - 2 = m + 12 by omega, show m + 12 ≠ 0 by omega, show 3 ≤ m + 14 by omega, show m + 14 - 3 = m + 11 by omega, show m + 11 ≠ 0 by omega, show 4 ≤ m + 14 by omega, show m + 14 - 4 = m + 10 by omega, show m + 10 ≠ 0 by omega, show m + 14 ≠ 1 by omega, show m + 14 ≠ 2 by omega, show m + 14 ≠ 3 by omega, show m + 14 ≠ 4 by omega, show m + 14 ≠ 5 by omega, show m + 14 ≠ 6 by omega, show m + 14 ≠ 7 by omega, show m + 14 ≠ 8 by omega, show m + 14 ≠ 9 by omega, show m + 14 ≠ 10 by omega, show m + 14 ≠ 11 by omega, show m + 14 ≠ 12 by omega, show m + 14 ≠ 13 by omega, if_true, if_false]
      have h := urecZ (m + 10) (by omega)
      simp only [add_assoc, Nat.reduceAdd, add_zero] at h
      linarith
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    rw [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega,
      show m + 4 - 4 = m by omega]
    exact urecZ m (by omega)
