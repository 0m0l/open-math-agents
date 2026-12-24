import OMAStatements.S_oeis_a224411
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

namespace A224411P

open Finset TMEngine2 OMA.S_oeis_a224411

/-! Unimodal lists under appending one entry. -/

def ND (l : List ℕ) : Prop := l.Pairwise (· ≤ ·)

theorem uni_snoc (l : List ℕ) (v : ℕ) (hl : l ≠ []) :
    Unimodal (l ++ [v]) ↔ ND l ∨ (Unimodal l ∧ v ≤ l.getLast hl) := by
  unfold Unimodal ND
  constructor
  · rintro ⟨m, h1, h2⟩
    by_cases hm : m ≤ l.length
    · rw [List.take_append_of_le_length hm] at h1
      rw [List.drop_append_of_le_length hm, List.pairwise_append] at h2
      by_cases he : m = l.length
      · left; rw [he, List.take_length] at h1; exact h1
      · right
        refine ⟨⟨m, h1, h2.1⟩, ?_⟩
        have hmem : l.getLast hl ∈ l.drop m := by
          rw [List.getLast_eq_getElem]
          apply List.mem_iff_getElem.mpr
          refine ⟨l.length - 1 - m, by simp; omega, ?_⟩
          rw [List.getElem_drop]; congr 1; omega
        exact h2.2.2 _ hmem v (by simp)
    · left
      push_neg at hm
      rw [List.take_of_length_le (by simp; omega), List.pairwise_append] at h1
      exact h1.1
  · rintro (h | ⟨⟨m, h1, h2⟩, hv⟩)
    · refine ⟨l.length, ?_, ?_⟩
      · rw [List.take_append_of_le_length le_rfl, List.take_length]; exact h
      · rw [List.drop_append_of_le_length le_rfl, List.drop_length]; simp
    · by_cases hm : m < l.length
      · refine ⟨m, ?_, ?_⟩
        · rw [List.take_append_of_le_length hm.le]; exact h1
        · rw [List.drop_append_of_le_length hm.le, List.pairwise_append]
          refine ⟨h2, by simp, ?_⟩
          intro a ha b hb
          simp only [List.mem_singleton] at hb
          subst hb
          refine le_trans hv ?_
          have hlast : l.getLast hl ∈ l.drop m := by
            rw [List.getLast_eq_getElem]
            apply List.mem_iff_getElem.mpr
            refine ⟨l.length - 1 - m, by simp; omega, ?_⟩
            rw [List.getElem_drop]; congr 1; omega
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
          rw [List.getLast_eq_getElem]
          have hj : l.length - 1 - m < (l.drop m).length := by simp; omega
          have hl2 : (l.drop m)[l.length - 1 - m] = l[l.length - 1] := by
            rw [List.getElem_drop]; congr 1; omega
          rw [← hl2]
          by_cases hij : i = l.length - 1 - m
          · subst hij; exact le_rfl
          · exact List.pairwise_iff_getElem.mp h2 i _ hi hj (by simp at hi hj; omega)
      · push_neg at hm
        refine ⟨l.length, ?_, ?_⟩
        · rw [List.take_append_of_le_length le_rfl, List.take_length]
          rw [List.take_of_length_le hm] at h1; exact h1
        · rw [List.drop_append_of_le_length le_rfl, List.drop_length]; simp

theorem nd_snoc (l : List ℕ) (v : ℕ) : ND (l ++ [v]) ↔ ND l ∧ ∀ x ∈ l, x ≤ v := by
  unfold ND; rw [List.pairwise_append]; simp




abbrev Col := Fin 2 × Fin 2 × Fin 2 × Fin 2
abbrev Fl := (Bool × Bool) × (Bool × Bool) × (Bool × Bool) × (Bool × Bool)
abbrev St := Option (Col × Fl)

def encR (u : Col) : ℕ := (u.1).val + 2 * (u.2.1).val + 4 * (u.2.2.1).val + 8 * (u.2.2.2).val
def encF (fl : Fl) : ℕ := 1 * ((fl.1).1.toNat + 2 * (fl.1).2.toNat) + 4 * ((fl.2.1).1.toNat + 2 * (fl.2.1).2.toNat) + 16 * ((fl.2.2.1).1.toNat + 2 * (fl.2.2.1).2.toNat) + 64 * ((fl.2.2.2).1.toNat + 2 * (fl.2.2.2).2.toNat)
def enc : St → ℕ
  | none => 4096
  | some (u, fl) => encR u + 16 * encF fl

def decR (k : ℕ) : Col := ((⟨k / 1 % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2), (⟨k / 2 % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2), (⟨k / 4 % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2), (⟨k / 8 % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2))
def decF (k : ℕ) : Fl := ((decide (k / 1 % 2 = 1), decide (k / 2 % 2 = 1)), (decide (k / 4 % 2 = 1), decide (k / 8 % 2 = 1)), (decide (k / 16 % 2 = 1), decide (k / 32 % 2 = 1)), (decide (k / 64 % 2 = 1), decide (k / 128 % 2 = 1)))
def dec (s : ℕ) : St := if s < 4096 then some (decR s, decF (s / 16)) else none

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 1000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem dec_enc : ∀ t : St, dec (enc t) = t := by decide +kernel

def vec (u : Col) : Fin 4 → Fin 2 := ![u.1, u.2.1, u.2.2.1, u.2.2.2]

theorem vec_eq (c : Fin 4 → Fin 2) : vec (c 0, c 1, c 2, c 3) = c := by
  funext i; fin_cases i <;> rfl

def chainP (u c : Fin 4 → Fin 2) : Prop := ∀ i : Fin 3, c i.castSucc ≤ u i.succ

instance (u c : Fin 4 → Fin 2) : Decidable (chainP u c) :=
  inferInstanceAs (Decidable (∀ i : Fin 3, c i.castSucc ≤ u i.succ))

def rowP (N : Bool) (p b : Fin 2) : Prop := N = true ∨ b ≤ p

instance (N : Bool) (p b : Fin 2) : Decidable (rowP N p b) := inferInstanceAs (Decidable (N = true ∨ b ≤ p))

def step : St → Col → St
  | none, _ => none
  | some (u, fl), c =>
    if chainP (vec u) (vec c) ∧ rowP fl.1.2 u.1 c.1 ∧ rowP fl.2.1.2 u.2.1 c.2.1 ∧ rowP fl.2.2.1.2 u.2.2.1 c.2.2.1 ∧ rowP fl.2.2.2.2 u.2.2.2 c.2.2.2 then
      some (c, ((fl.1.1 && decide (c.1 = 0), fl.1.2 && (decide (c.1 = 1) || fl.1.1)), (fl.2.1.1 && decide (c.2.1 = 0), fl.2.1.2 && (decide (c.2.1 = 1) || fl.2.1.1)), (fl.2.2.1.1 && decide (c.2.2.1 = 0), fl.2.2.1.2 && (decide (c.2.2.1 = 1) || fl.2.2.1.1)), (fl.2.2.2.1 && decide (c.2.2.2 = 0), fl.2.2.2.2 && (decide (c.2.2.2 = 1) || fl.2.2.2.1))))
    else none

def start (c : Col) : St := some (c, ((decide (c.1 = 0), true), (decide (c.2.1 = 0), true), (decide (c.2.2.1 = 0), true), (decide (c.2.2.2 = 0), true)))

def f (s k : ℕ) : ℕ := enc (step (dec s) (decR k))
def ι (k : ℕ) : ℕ := enc (start (decR k))
def acc (s : ℕ) : ℕ := if s < 4096 then 1 else 0

def eR (c : Fin 4 → Fin 2) : Fin 16 := ⟨encR (c 0, c 1, c 2, c 3), by
  show (c 0).val + 2 * (c 1).val + 4 * (c 2).val + 8 * (c 3).val < 16
  have := (c 0).isLt; have := (c 1).isLt; have := (c 2).isLt; have := (c 3).isLt
  omega⟩

set_option maxRecDepth 100000 in
theorem vec_decR_eR : ∀ c : Fin 4 → Fin 2, vec (decR (eR c)) = c := by decide +kernel
set_option maxRecDepth 100000 in
theorem eR_vec_decR : ∀ k : Fin 16, eR (vec (decR k)) = k := by decide +kernel
set_option maxRecDepth 100000 in
theorem decR_eR : ∀ c : Fin 4 → Fin 2, decR (eR c) = (c 0, c 1, c 2, c 3) := by decide +kernel

def e : (Fin 4 → Fin 2) ≃ Fin 16 where
  toFun := eR
  invFun k := vec (decR k)
  left_inv c := vec_decR_eR c
  right_inv k := eR_vec_decR k

theorem decR_e (c : Fin 4 → Fin 2) : decR (e c) = (c 0, c 1, c 2, c 3) := decR_eR c

/-! Row properties of an array given by its columns. -/

def rw' {m : ℕ} (x : Fin m → Fin 4 → Fin 2) (i : Fin 4) : List ℕ := List.ofFn (fun j => ((x j i : Fin 2) : ℕ))
def PZ {m : ℕ} (x : Fin m → Fin 4 → Fin 2) (i : Fin 4) : Prop := ∀ j, x j i = 0
def PN {m : ℕ} (x : Fin m → Fin 4 → Fin 2) (i : Fin 4) : Prop := ND (rw' x i)
def PU {m : ℕ} (x : Fin m → Fin 4 → Fin 2) (i : Fin 4) : Prop := Unimodal (rw' x i)
def chainX {m : ℕ} (x : Fin m → Fin 4 → Fin 2) : Prop :=
  ∀ j j' : Fin m, j'.val = j.val + 1 → chainP (x j) (x j')

theorem sol_iff {m : ℕ} (x : Fin m → Fin 4 → Fin 2) :
    IsSolution (List.ofFn x) ↔ (∀ i, PU x i) ∧ chainX x := by
  unfold IsSolution PU chainX rw' chainP
  apply and_congr
  · apply forall_congr'; intro i
    rw [List.map_ofFn]; rfl
  · rw [List.isChain_ofFn]
    constructor
    · intro H j j' h
      have := H j.val (by have := j'.isLt; omega)
      have e1 : (⟨j.val, by have := j'.isLt; omega⟩ : Fin m) = j := rfl
      have e2 : (⟨j.val + 1, by have := j'.isLt; omega⟩ : Fin m) = j' := Fin.ext h.symm
      rw [e2] at this; exact this
    · intro H k hk; exact H ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl

theorem rw_snoc {n : ℕ} (x : Fin (n + 2) → Fin 4 → Fin 2) (i : Fin 4) :
    rw' x i = rw' (Fin.init x) i ++ [((x (Fin.last _) i : Fin 2) : ℕ)] := by
  unfold rw'
  rw [List.ofFn_succ', List.concat_eq_append]
  rfl

theorem rw_ne {n : ℕ} (x : Fin (n + 1) → Fin 4 → Fin 2) (i : Fin 4) : rw' x i ≠ [] := by
  simp [rw']

theorem rw_last {n : ℕ} (x : Fin (n + 1) → Fin 4 → Fin 2) (i : Fin 4) :
    (rw' x i).getLast (rw_ne x i) = ((x (Fin.last n) i : Fin 2) : ℕ) := by
  simp only [rw', List.getLast_eq_getElem, List.getElem_ofFn, List.length_ofFn]
  congr 3

theorem PZ_snoc {n : ℕ} (x : Fin (n + 2) → Fin 4 → Fin 2) (i : Fin 4) :
    PZ x i ↔ PZ (Fin.init x) i ∧ x (Fin.last _) i = 0 := by
  unfold PZ; rw [Fin.forall_fin_succ']; rfl

theorem PN_snoc {n : ℕ} (x : Fin (n + 2) → Fin 4 → Fin 2) (i : Fin 4) :
    PN x i ↔ PN (Fin.init x) i ∧ (x (Fin.last _) i = 1 ∨ PZ (Fin.init x) i) := by
  unfold PN
  rw [rw_snoc, nd_snoc]
  apply and_congr_right; intro _
  unfold rw' PZ
  simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
  constructor
  · intro h
    by_cases hb : x (Fin.last _) i = 1
    · exact Or.inl hb
    · right; intro j
      have := h j
      have hb0 : x (Fin.last _) i = 0 := by omega
      rw [hb0] at this
      simpa using this
  · rintro (h | h) j
    · rw [h]; have := (x j.castSucc i).isLt; simp; omega
    · show ((Fin.init x j i : Fin 2) : ℕ) ≤ _
      rw [h j]; simp

theorem PU_snoc {n : ℕ} (x : Fin (n + 2) → Fin 4 → Fin 2) (i : Fin 4) :
    PU x i ↔ PN (Fin.init x) i ∨ (PU (Fin.init x) i ∧ x (Fin.last _) i ≤ Fin.init x (Fin.last n) i) := by
  unfold PU PN
  rw [rw_snoc, uni_snoc _ _ (rw_ne (Fin.init x) i), rw_last]
  rfl

theorem PU_zero (x : Fin 1 → Fin 4 → Fin 2) (i : Fin 4) : PU x i := by
  refine ⟨1, ?_, ?_⟩ <;> simp [rw']

theorem PN_zero (x : Fin 1 → Fin 4 → Fin 2) (i : Fin 4) : PN x i := by
  simp [PN, rw', ND]

theorem PZ_zero (x : Fin 1 → Fin 4 → Fin 2) (i : Fin 4) : PZ x i ↔ x 0 i = 0 := by
  unfold PZ; rw [Fin.forall_fin_one]

open Classical in
noncomputable def semS {n : ℕ} (x : Fin (n + 1) → Fin 4 → Fin 2) : St :=
  if IsSolution (List.ofFn x) then some ((x (Fin.last n) 0, x (Fin.last n) 1, x (Fin.last n) 2, x (Fin.last n) 3), ((decide (PZ x 0), decide (PN x 0)), (decide (PZ x 1), decide (PN x 1)), (decide (PZ x 2), decide (PN x 2)), (decide (PZ x 3), decide (PN x 3)))) else none

noncomputable def sem (n : ℕ) (x : Fin (n + 1) → Fin 4 → Fin 2) : ℕ := enc (semS x)

theorem allPU (P : Fin 4 → Prop) : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2, h 3⟩
  · rintro ⟨h0, h1, h2, h3⟩ i; fin_cases i <;> assumption

open Classical in
theorem semS_succ {n : ℕ} (x : Fin (n + 2) → Fin 4 → Fin 2) :
    semS x = step (semS (Fin.init x)) (x (Fin.last _) 0, x (Fin.last _) 1, x (Fin.last _) 2, x (Fin.last _) 3) := by
  have hch : chainX x ↔ chainX (Fin.init x) ∧ chainP (x (Fin.last n).castSucc) (x (Fin.last _)) :=
    forall_pair_snoc (fun j j' => chainP (x j) (x j'))
  unfold semS
  by_cases hy : IsSolution (List.ofFn (Fin.init x))
  · rw [if_pos hy]
    have hy' := (sol_iff _).mp hy
    have key : IsSolution (List.ofFn x) ↔ chainP (Fin.init x (Fin.last n)) (x (Fin.last _)) ∧
        (PN (Fin.init x) 0 ∨ x (Fin.last _) 0 ≤ Fin.init x (Fin.last n) 0) ∧ (PN (Fin.init x) 1 ∨ x (Fin.last _) 1 ≤ Fin.init x (Fin.last n) 1) ∧ (PN (Fin.init x) 2 ∨ x (Fin.last _) 2 ≤ Fin.init x (Fin.last n) 2) ∧ (PN (Fin.init x) 3 ∨ x (Fin.last _) 3 ≤ Fin.init x (Fin.last n) 3) := by
      rw [sol_iff, hch, allPU (fun i => PU x i), PU_snoc, PU_snoc, PU_snoc, PU_snoc]
      have := hy'.1
      rw [allPU (fun i => PU (Fin.init x) i)] at this
      tauto
    simp only [step, vec_eq, rowP, decide_eq_true_eq]
    by_cases hx : IsSolution (List.ofFn x)
    · rw [if_pos hx, if_pos (key.mp hx)]
      simp only [Option.some.injEq, Prod.mk.injEq, true_and]
      simp only [PZ_snoc, PN_snoc, Bool.decide_and, Bool.decide_or]
      simp
    · rw [if_neg hx, if_neg (fun h => hx (key.mpr h))]
  · rw [if_neg hy, if_neg]
    · rfl
    · intro h
      apply hy
      rw [sol_iff] at h ⊢
      refine ⟨fun i => ?_, (hch.mp h.2).1⟩
      rcases (PU_snoc x i).mp (h.1 i) with h' | h'
      · unfold PU; unfold PN at h'
        exact ⟨(rw' (Fin.init x) i).length, by rw [List.take_length]; exact h', by simp⟩
      · exact h'.1

theorem sem_succ (n : ℕ) (x : Fin (n + 2) → Fin 4 → Fin 2) :
    sem (n + 1) x = f (sem n (Fin.init x)) (e (x (Fin.last _))) := by
  unfold sem f
  rw [dec_enc, decR_e, semS_succ]

open Classical in
theorem sem_zero (x : Fin 1 → Fin 4 → Fin 2) : sem 0 x = ι (e (x 0)) := by
  unfold sem ι
  rw [decR_e]
  congr 1
  have hs : IsSolution (List.ofFn x) := by
    rw [sol_iff]
    exact ⟨PU_zero x, fun j j' h => by have := j.isLt; have := j'.isLt; omega⟩
  unfold semS start
  rw [if_pos hs]
  simp only [PZ_zero, PN_zero, decide_true]
  rfl

set_option maxRecDepth 100000 in
theorem enc_some_lt : ∀ t : Col × Fl, enc (some t) < 4096 := by decide +kernel

open Classical in
theorem acc_sem (n : ℕ) (x : Fin (n + 1) → Fin 4 → Fin 2) :
    acc (sem n x) = if IsSolution (List.ofFn x) then 1 else 0 := by
  unfold acc sem semS
  by_cases h : IsSolution (List.ofFn x)
  · rw [if_pos h, if_pos h, if_pos (enc_some_lt _)]
  · rw [if_neg h, if_neg h]; decide

theorem card_eq (n : ℕ) :
    a n = Nat.card {x : Fin n → Fin 4 → Fin 2 // IsSolution (List.ofFn x)} := by
  unfold a
  apply Nat.card_congr
  exact {
    toFun := fun l => ⟨fun i => l.1.get (Fin.cast l.2.1.symm i), by
      have : List.ofFn (fun i => l.1.get (Fin.cast l.2.1.symm i)) = l.1 := by
        apply List.ext_get (by simp [l.2.1]); intro k h1 h2; simp
      rw [this]; exact l.2.2⟩
    invFun := fun x => ⟨List.ofFn x.1, by simp, x.2⟩
    left_inv := fun l => by
      apply Subtype.ext
      apply List.ext_get (by simp [l.2.1]); intro k h1 h2; simp
    right_inv := fun x => by
      apply Subtype.ext; funext i; simp }

theorem a_eq (n : ℕ) : a (n + 1) = ∑ k ∈ range 16, (W f 16)^[n] acc (ι k) := by
  classical
  rw [card_eq, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
    ← sum_sem e sem f ι sem_zero sem_succ n acc]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [acc_sem]

/-! Kernel tables: live states with their live successors, and packed level vectors. -/

def B : ℕ := 17

def D : List (ℕ × List ℕ) := [(0, [0]), (33, [0]), (48, [48]), (130, [0]), (163, [0, 33]), (178, [48, 33]), (192, [192]), (240, [240]), (516, [0]), (549, [0]), (564, [48]), (646, [0, 130]), (679, [0, 33, 130, 163]), (694, [48, 33, 178, 163]), (708, [192, 130]), (756, [240, 178]), (768, [768]), (801, [768]), (816, [816]), (960, [960]), (1008, [1008]), (2056, [0, 2056]), (2089, [0, 2056]), (2104, [48, 2104]), (2186, [0, 2056]), (2219, [0, 33, 2056, 2089]), (2234, [48, 33, 2104, 2089]), (2248, [192, 2248]), (2296, [240, 2296]), (2572, [0, 516, 2056, 2572]), (2605, [0, 516, 2056, 2572]), (2620, [48, 564, 2104, 2620]), (2702, [0, 130, 516, 646, 2056, 2186, 2572, 2702]), (2735, [0, 33, 130, 163, 516, 549, 646, 679, 2056, 2089, 2186, 2219, 2572, 2605, 2702, 2735]), (2750, [48, 33, 178, 163, 564, 549, 694, 679, 2104, 2089, 2234, 2219, 2620, 2605, 2750, 2735]), (2764, [192, 130, 708, 646, 2248, 2186, 2764, 2702]), (2797, [192, 130, 708, 646, 2248, 2186, 2764, 2702]), (2812, [240, 178, 756, 694, 2296, 2234, 2812, 2750]), (2824, [768, 516, 2824, 2572]), (2857, [768, 516, 2824, 2572]), (2872, [816, 564, 2872, 2620]), (2987, [768, 801, 516, 549, 2824, 2857, 2572, 2605]), (3002, [816, 801, 564, 549, 2872, 2857, 2620, 2605]), (3016, [960, 708, 3016, 2764]), (3049, [960, 708, 3016, 2764]), (3064, [1008, 756, 3064, 2812]), (3072, [3072, 2056]), (3105, [3072, 2056]), (3120, [3120, 2104]), (3202, [3072, 2056]), (3235, [3072, 3105, 2056, 2089]), (3250, [3120, 3105, 2104, 2089]), (3264, [3264, 2248]), (3312, [3312, 2296]), (3751, [3072, 3105, 3202, 3235, 2056, 2089, 2186, 2219]), (3766, [3120, 3105, 3250, 3235, 2104, 2089, 2234, 2219]), (3813, [3264, 3202, 2248, 2186]), (3828, [3312, 3250, 2296, 2234]), (3840, [3840, 2824]), (3873, [3840, 2824]), (3888, [3888, 2872]), (4003, [3840, 3873, 2824, 2857]), (4018, [3888, 3873, 2872, 2857]), (4032, [4032, 3016]), (4065, [4032, 3016]), (4080, [4080, 3064])]

def T : ℕ → ℕ → ℕ
  | 0 => acc
  | j + 1 => fun s => ((((D.find? (·.1 == s)).map (·.2)).getD []).map (T j)).sum

def I0 : List ℕ := [4080, 4065, 4018, 4003, 3828, 3813, 3766, 3751, 3064, 3049, 3002, 2987, 2812, 2797, 2750, 2735]


set_option maxRecDepth 100000 in
theorem hD : ∀ p ∈ D, ((List.range 16).map (f p.1)).filter (fun t => t != 4096) = p.2 := by decide +kernel

set_option maxRecDepth 100000 in
theorem hcl : ∀ p ∈ D, ∀ t ∈ p.2, t ∈ D.map Prod.fst := by decide +kernel

set_option maxRecDepth 100000 in
theorem hfd : ∀ k < 16, f 4096 k = 4096 := by decide +kernel

set_option maxRecDepth 100000 in
theorem hI : ((List.range 16).map ι).filter (fun t => t != 4096) = I0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem hIcl : ∀ t ∈ I0, t ∈ D.map Prod.fst := by decide +kernel

theorem hacc : acc 4096 = 0 := by decide

set_option maxRecDepth 100000 in
theorem hT0 : ∀ p ∈ D, acc p.1 = T 0 p.1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem hT : ∀ j < 11, ∀ p ∈ D, (p.2.map (T j)).sum = T (j + 1) p.1 := by decide +kernel

theorem V_eq : ∀ j ≤ 11, ∀ p ∈ D, (W f 16)^[j] acc p.1 = T j p.1 :=
  iter_table f 16 4096 D hD hcl hfd acc hacc T hT0 11 hT

theorem sum_I0 (g : ℕ → ℕ) (hg : g 4096 = 0) : ∑ k ∈ range 16, g (ι k) = (I0.map g).sum := by
  rw [sum_range_list, ← hI, list_sum_filter _ _ _ hg, List.map_map]
  rfl

theorem a_list (m : ℕ) : a (m + 1) = (I0.map ((W f 16)^[m] acc)).sum := by
  rw [a_eq, sum_I0 _ (iter_dead f 16 4096 hfd acc hacc m)]

theorem a_val (m : ℕ) (hm : m ≤ 11) : a (m + 1) = (I0.map (T m)).sum := by
  rw [a_list]
  congr 1
  apply List.map_congr_left
  intro t ht
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (hIcl t ht)
  exact V_eq m hm q hq

theorem hv1 : a 1 = 16 := by
  rw [a_val 0 (by norm_num)]
  decide +kernel

theorem hv2 : a 2 = 108 := by
  rw [a_val 1 (by norm_num)]
  decide +kernel

theorem hv3 : a 3 = 358 := by
  rw [a_val 2 (by norm_num)]
  decide +kernel

theorem hv4 : a 4 = 884 := by
  rw [a_val 3 (by norm_num)]
  decide +kernel

theorem hv5 : a 5 = 1928 := by
  rw [a_val 4 (by norm_num)]
  decide +kernel

theorem hv6 : a 6 = 3902 := by
  rw [a_val 5 (by norm_num)]
  decide +kernel

theorem hv7 : a 7 = 7490 := by
  rw [a_val 6 (by norm_num)]
  decide +kernel

theorem hv8 : a 8 = 13784 := by
  rw [a_val 7 (by norm_num)]
  decide +kernel

theorem hv9 : a 9 = 24467 := by
  rw [a_val 8 (by norm_num)]
  decide +kernel

theorem hv10 : a 10 = 42053 := by
  rw [a_val 9 (by norm_num)]
  decide +kernel

theorem hv11 : a 11 = 70195 := by
  rw [a_val 10 (by norm_num)]
  decide +kernel

theorem hv12 : a 12 = 114073 := by
  rw [a_val 11 (by norm_num)]
  decide +kernel

def P : List (ℕ × ℕ) := [(1, 9), (36, 7), (126, 5), (84, 3), (9, 1)]
def Q : List (ℕ × ℕ) := [(9, 8), (84, 6), (126, 4), (36, 2), (1, 0)]

theorem lin_T (L : List (ℕ × ℕ)) (hL : ∀ q ∈ L, 2 + q.2 ≤ 11) (p : ℕ × List ℕ) (hp : p ∈ D) :
    lin (fun j => (W f 16)^[j] acc) L 2 p.1 = (L.map fun q => q.1 * T (2 + q.2) p.1).sum := by
  unfold lin
  congr 1
  apply List.map_congr_left
  intro q hq
  dsimp only
  rw [V_eq _ (hL q hq) p hp]

set_option maxRecDepth 100000 in
theorem base : ∀ p ∈ D, lin (fun j => (W f 16)^[j] acc) P 2 p.1 = lin (fun j => (W f 16)^[j] acc) Q 2 p.1 := by
  intro p hp
  rw [lin_T P (by decide) p hp, lin_T Q (by decide) p hp]
  revert p
  decide +kernel

theorem lin_dead (L : List (ℕ × ℕ)) (m : ℕ) : lin (fun j => (W f 16)^[j] acc) L m 4096 = 0 := by
  unfold lin
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
  dsimp only
  rw [iter_dead f 16 4096 hfd acc hacc, mul_zero]

theorem urec (m : ℕ) (hm : 2 ≤ m) :
    (P.map fun q => q.1 * a (m + q.2 + 1)).sum = (Q.map fun q => q.1 * a (m + q.2 + 1)).sum := by
  simp only [a_eq]
  rw [TMEngine2.lin_sum (fun j => (W f 16)^[j] acc) ι 16 P m, TMEngine2.lin_sum (fun j => (W f 16)^[j] acc) ι 16 Q m,
    sum_I0 _ (lin_dead P m), sum_I0 _ (lin_dead Q m)]
  congr 1
  apply List.map_congr_left
  intro t ht
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (hIcl t ht)
  exact rec_lift f 16 4096 D hD hcl hfd acc hacc P Q 2 base m hm q hq


theorem urecZ (m : ℕ) (hm : 2 ≤ m) : (a (m + 10) : ℤ) = 9 * (a (m + 9) : ℤ) - 36 * (a (m + 8) : ℤ) + 84 * (a (m + 7) : ℤ) - 126 * (a (m + 6) : ℤ) + 126 * (a (m + 5) : ℤ) - 84 * (a (m + 4) : ℤ) + 36 * (a (m + 3) : ℤ) - 9 * (a (m + 2) : ℤ) + (a (m + 1) : ℤ) := by
  have hr := urec m hm
  simp only [P, Q, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_assoc, Nat.reduceAdd, add_zero] at hr
  have := congrArg (fun t : ℕ => (t : ℤ)) hr
  push_cast at this
  linarith

end A224411P

theorem OMA.solution : type_of% @OMA.S_oeis_a224411.main := by
  open A224411P OMA.S_oeis_a224411 PowerSeries in
  refine ⟨?_, fun n hn => ?_⟩
  · set Fs := PowerSeries.mk (fun n => (a (n + 1) : ℚ)) with hFs
    rw [show Fs * (1 - X) ^ 9 = Fs - 9 * (Fs * X ^ 1) + 36 * (Fs * X ^ 2) - 84 * (Fs * X ^ 3) + 126 * (Fs * X ^ 4) - 126 * (Fs * X ^ 5) + 84 * (Fs * X ^ 6) - 36 * (Fs * X ^ 7) + 9 * (Fs * X ^ 8) - (Fs * X ^ 9) by ring]
    rw [show (16 - 36 * X - 38 * X ^ 2 + 206 * X ^ 3 - 196 * X ^ 4 - 106 * X ^ 5 + 368 * X ^ 6 - 334 * X ^ 7 + 155 * X ^ 8 - 38 * X ^ 9 + 4 * X ^ 10 : PowerSeries ℚ) = 16 - 36 * X ^ 1 - 38 * X ^ 2 + 206 * X ^ 3 - 196 * X ^ 4 - 106 * X ^ 5 + 368 * X ^ 6 - 334 * X ^ 7 + 155 * X ^ 8 - 38 * X ^ 9 + 4 * X ^ 10 by ring]
    rw [show (368 : PowerSeries ℚ) = C (368 : ℚ) from (map_ofNat C 368).symm, show (334 : PowerSeries ℚ) = C (334 : ℚ) from (map_ofNat C 334).symm, show (206 : PowerSeries ℚ) = C (206 : ℚ) from (map_ofNat C 206).symm, show (196 : PowerSeries ℚ) = C (196 : ℚ) from (map_ofNat C 196).symm, show (155 : PowerSeries ℚ) = C (155 : ℚ) from (map_ofNat C 155).symm, show (126 : PowerSeries ℚ) = C (126 : ℚ) from (map_ofNat C 126).symm, show (106 : PowerSeries ℚ) = C (106 : ℚ) from (map_ofNat C 106).symm, show (84 : PowerSeries ℚ) = C (84 : ℚ) from (map_ofNat C 84).symm, show (38 : PowerSeries ℚ) = C (38 : ℚ) from (map_ofNat C 38).symm, show (36 : PowerSeries ℚ) = C (36 : ℚ) from (map_ofNat C 36).symm, show (16 : PowerSeries ℚ) = C (16 : ℚ) from (map_ofNat C 16).symm, show (9 : PowerSeries ℚ) = C (9 : ℚ) from (map_ofNat C 9).symm, show (4 : PowerSeries ℚ) = C (4 : ℚ) from (map_ofNat C 4).symm]
    ext n
    simp only [map_add, map_sub, map_neg, coeff_C_mul, coeff_X_pow, coeff_one, coeff_C]
    simp only [coeff_mul_X_pow', hFs, coeff_mk]
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ 11 ≤ n by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hbig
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
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
      simp only [show 1 ≤ m + 11 by omega, show m + 11 - 1 = m + 10 by omega, show 2 ≤ m + 11 by omega, show m + 11 - 2 = m + 9 by omega, show 3 ≤ m + 11 by omega, show m + 11 - 3 = m + 8 by omega, show 4 ≤ m + 11 by omega, show m + 11 - 4 = m + 7 by omega, show 5 ≤ m + 11 by omega, show m + 11 - 5 = m + 6 by omega, show 6 ≤ m + 11 by omega, show m + 11 - 6 = m + 5 by omega, show 7 ≤ m + 11 by omega, show m + 11 - 7 = m + 4 by omega, show 8 ≤ m + 11 by omega, show m + 11 - 8 = m + 3 by omega, show 9 ≤ m + 11 by omega, show m + 11 - 9 = m + 2 by omega, show m + 11 ≠ 0 by omega, show m + 11 ≠ 1 by omega, show m + 11 ≠ 2 by omega, show m + 11 ≠ 3 by omega, show m + 11 ≠ 4 by omega, show m + 11 ≠ 5 by omega, show m + 11 ≠ 6 by omega, show m + 11 ≠ 7 by omega, show m + 11 ≠ 8 by omega, show m + 11 ≠ 9 by omega, show m + 11 ≠ 10 by omega, if_true, if_false]
      have h := urecZ (m + 2) (by omega)
      simp only [add_assoc, Nat.reduceAdd, add_zero] at h
      have hq := congrArg (fun t : ℤ => (t : ℚ)) h
      push_cast at hq
      linarith
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
    rw [show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega]
    exact urecZ m (by omega)
