import OMAStatements.S_oeis_a223963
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

namespace A223963P

open Finset TMEngine2 OMA.S_oeis_a223963

abbrev Col := Fin 4 × Fin 4 × Fin 4
abbrev St := Option (Option (Fin 4 × Fin 4) × Col)

def encC (c : Col) : ℕ := c.1.val + 4 * c.2.1.val + 16 * c.2.2.val

def enc : St → ℕ
  | none => 1088
  | some (none, c) => encC c
  | some (some (u0, u2), c) => encC c + 64 * (1 + u0.val + 4 * u2.val)

def decC (k : ℕ) : Col :=
  (⟨k % 4, Nat.mod_lt _ (by norm_num)⟩, ⟨k / 4 % 4, Nat.mod_lt _ (by norm_num)⟩,
    ⟨k / 16 % 4, Nat.mod_lt _ (by norm_num)⟩)

def dec (s : ℕ) : St :=
  if s < 64 then some (none, decC s)
  else if s < 1088 then
    some (some (⟨(s / 64 - 1) % 4, Nat.mod_lt _ (by norm_num)⟩, ⟨(s / 64 - 1) / 4 % 4, Nat.mod_lt _ (by norm_num)⟩),
      decC s)
  else none

set_option maxRecDepth 100000 in
theorem dec_enc : ∀ t : St, dec (enc t) = t := by decide

def vec (c : Col) : Fin 3 → Fin 4 := ![c.1, c.2.1, c.2.2]

def LOK (_c : Col) : Prop := True

instance (c : Col) : Decidable (LOK c) := inferInstanceAs (Decidable True)

instance (u v : Fin 3 → Fin 4) : Decidable (BlockOK u v) :=
  inferInstanceAs (Decidable ((∀ i : Fin 3, u i ≤ v i) ∧ u 0 ≤ v 1 ∧ u 1 ≤ v 2))

instance (u v w : Fin 3 → Fin 4) : Decidable (TriOK u v w) :=
  inferInstanceAs (Decidable (¬ (v 1 < u 2 ∧ v 1 < w 0)))


def triP : Option (Fin 4 × Fin 4) → Col → Col → Prop
  | none, _, _ => True
  | some (u0, u2), v, c => TriOK ![u0, 0, u2] (vec v) (vec c)

instance triPDec : ∀ p v c, Decidable (triP p v c)
  | none, _, _ => instDecidableTrue
  | some (u0, u2), v, c => inferInstanceAs (Decidable (TriOK ![u0, 0, u2] (vec v) (vec c)))

def step : St → Col → St
  | none, _ => none
  | some (p, v), c =>
    if LOK c ∧ BlockOK (vec v) (vec c) ∧ triP p v c then some (some (v.1, v.2.2), c)
    else none

def start (c : Col) : St := if LOK c then some (none, c) else none

def f (s k : ℕ) : ℕ := enc (step (dec s) (decC k))
def ι (k : ℕ) : ℕ := enc (start (decC k))
def acc (s : ℕ) : ℕ := if s < 1088 then 1 else 0

def e : (Fin 3 → Fin 4) ≃ Fin 64 := finFunctionFinEquiv

theorem e_val (c : Fin 3 → Fin 4) : (e c : ℕ) = (c 0).val + 4 * (c 1).val + 16 * (c 2).val := by
  unfold e
  rw [finFunctionFinEquiv_apply, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
  ring

theorem decC_e (c : Fin 3 → Fin 4) : decC (e c) = (c 0, c 1, c 2) := by
  rw [e_val]
  have h0 := (c 0).isLt
  have h1 := (c 1).isLt
  have h2 := (c 2).isLt
  simp only [decC, Prod.mk.injEq, Fin.ext_iff]
  omega

theorem vec_eq (c : Fin 3 → Fin 4) : vec (c 0, c 1, c 2) = c := by
  funext i; fin_cases i <;> rfl

theorem Good_snoc {n : ℕ} (x : Fin (n + 2) → Fin 3 → Fin 4) :
    Good x ↔ Good (Fin.init x) ∧ LOK (x (Fin.last _) 0, x (Fin.last _) 1, x (Fin.last _) 2) ∧
      BlockOK (x (Fin.last n).castSucc) (x (Fin.last _)) ∧
      (∀ i j : Fin (n + 2), j.val = i.val + 1 → j.val = n → TriOK (x i) (x j) (x (Fin.last _))) := by
  unfold Good
  rw [forall_pair_snoc (fun i j => BlockOK (x i) (x j)),
    forall_triple_snoc (fun i j l => TriOK (x i) (x j) (x l))]
  unfold LOK
  tauto

open Classical in
noncomputable def semS : {n : ℕ} → (Fin (n + 1) → Fin 3 → Fin 4) → St
  | 0, x => if Good x then some (none, (x 0 0, x 0 1, x 0 2)) else none
  | n + 1, x =>
    if Good x then
      some (some (x (Fin.last n).castSucc 0, x (Fin.last n).castSucc 2),
        (x (Fin.last _) 0, x (Fin.last _) 1, x (Fin.last _) 2))
    else none

noncomputable def sem (n : ℕ) (x : Fin (n + 1) → Fin 3 → Fin 4) : ℕ := enc (semS x)

theorem tri_vec (u0 u2 : Fin 4) (v c : Fin 3 → Fin 4) (u : Fin 3 → Fin 4) (h0 : u 0 = u0) (h2 : u 2 = u2) :
    TriOK ![u0, 0, u2] v c ↔ TriOK u v c := by
  subst h0 h2
  unfold TriOK
  rfl

open Classical in
theorem semS_succ {n : ℕ} (x : Fin (n + 2) → Fin 3 → Fin 4) :
    semS x = step (semS (Fin.init x)) (x (Fin.last _) 0, x (Fin.last _) 1, x (Fin.last _) 2) := by
  cases n with
  | zero =>
    have hT : (∀ i j : Fin 2, j.val = i.val + 1 → j.val = 0 → TriOK (x i) (x j) (x (Fin.last _))) := by
      intro i j h1 h2; omega
    simp only [semS, step]
    by_cases hy : Good (Fin.init x)
    · rw [if_pos hy]
      simp only [vec_eq, triP, and_true]
      by_cases hx : Good x
      · rw [if_pos hx, if_pos]
        · rfl
        · have := (Good_snoc x).mp hx
          exact ⟨this.2.1, this.2.2.1⟩
      · rw [if_neg hx, if_neg]
        intro h
        exact hx ((Good_snoc x).mpr ⟨hy, h.1, h.2, hT⟩)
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
    by_cases hy : Good (Fin.init x)
    · rw [if_pos hy]
      simp only [vec_eq, triP]
      have htv := tri_vec (Fin.init x (Fin.last m).castSucc 0) (Fin.init x (Fin.last m).castSucc 2)
        (fun i => Fin.init x (Fin.last (m + 1)) i) (x (Fin.last _)) (x ⟨m, by omega⟩) rfl rfl
      by_cases hx : Good x
      · rw [if_pos hx, if_pos]
        · rfl
        · have := (Good_snoc x).mp hx
          refine ⟨this.2.1, this.2.2.1, ?_⟩
          rw [htv]
          exact hT.mp this.2.2.2
      · rw [if_neg hx, if_neg]
        intro h
        refine hx ((Good_snoc x).mpr ⟨hy, h.1, h.2.1, hT.mpr ?_⟩)
        exact (htv.mp h.2.2)
    · rw [if_neg hy, if_neg (fun h => hy ((Good_snoc x).mp h).1)]

theorem sem_succ (n : ℕ) (x : Fin (n + 2) → Fin 3 → Fin 4) :
    sem (n + 1) x = f (sem n (Fin.init x)) (e (x (Fin.last _))) := by
  unfold sem f
  rw [dec_enc, decC_e, semS_succ]

open Classical in
theorem sem_zero (x : Fin 1 → Fin 3 → Fin 4) : sem 0 x = ι (e (x 0)) := by
  unfold sem ι
  rw [decC_e]
  congr 1
  simp only [semS, start]
  have hg : Good x ↔ LOK (x 0 0, x 0 1, x 0 2) := by
    unfold Good
    unfold LOK
    constructor
    · intro _; trivial
    · intro _
      refine ⟨fun i j hh => ?_, fun i j l h1 h2 => ?_⟩
      · have := i.isLt; have := j.isLt; omega
      · have := i.isLt; have := j.isLt; omega
  by_cases h : LOK (x 0 0, x 0 1, x 0 2)
  · rw [if_pos (hg.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hg.mp h')), if_neg h]

theorem acc_sem (n : ℕ) (x : Fin (n + 1) → Fin 3 → Fin 4) :
    acc (sem n x) = @ite _ (Good x) (Classical.propDecidable _) 1 0 := by
  unfold acc sem
  cases n with
  | zero =>
    simp only [semS]
    split_ifs
    all_goals (try simp_all [enc, encC])
    all_goals omega
  | succ n =>
    simp only [semS]
    split_ifs
    all_goals (try simp_all [enc, encC])
    all_goals omega

theorem a_succ (n : ℕ) : a (n + 1) = ∑ k ∈ range 64, (W f 64)^[n] acc (ι k) := by
  classical
  unfold a
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
    ← sum_sem e sem f ι sem_zero sem_succ n acc]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [acc_sem]
  try congr 1

/-! Kernel tables: live states with their live successors, and packed level vectors. -/

def B : ℕ := 25


def D : List (ℕ × List ℕ) := [(0, [64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127]), (1, [133, 134, 135, 137, 138, 139, 141, 142, 143, 149, 150, 151, 153, 154, 155, 157, 158, 159, 165, 166, 167, 169, 170, 171, 173, 174, 175, 181, 182, 183, 185, 186, 187, 189, 190, 191]), (2, [202, 203, 206, 207, 218, 219, 222, 223, 234, 235, 238, 239, 250, 251, 254, 255]), (3, [271, 287, 303, 319]), (4, [84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127]), (5, [149, 150, 151, 153, 154, 155, 157, 158, 159, 165, 166, 167, 169, 170, 171, 173, 174, 175, 181, 182, 183, 185, 186, 187, 189, 190, 191]), (6, [218, 219, 222, 223, 234, 235, 238, 239, 250, 251, 254, 255]), (7, [287, 303, 319]), (8, [104, 105, 106, 107, 108, 109, 110, 111, 120, 121, 122, 123, 124, 125, 126, 127]), (9, [169, 170, 171, 173, 174, 175, 185, 186, 187, 189, 190, 191]), (10, [234, 235, 238, 239, 250, 251, 254, 255]), (11, [303, 319]), (12, [124, 125, 126, 127]), (13, [189, 190, 191]), (14, [254, 255]), (15, [319]), (16, [336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383]), (17, [405, 406, 407, 409, 410, 411, 413, 414, 415, 421, 422, 423, 425, 426, 427, 429, 430, 431, 437, 438, 439, 441, 442, 443, 445, 446, 447]), (18, [474, 475, 478, 479, 490, 491, 494, 495, 506, 507, 510, 511]), (19, [543, 559, 575]), (20, [340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383]), (21, [405, 406, 407, 409, 410, 411, 413, 414, 415, 421, 422, 423, 425, 426, 427, 429, 430, 431, 437, 438, 439, 441, 442, 443, 445, 446, 447]), (22, [474, 475, 478, 479, 490, 491, 494, 495, 506, 507, 510, 511]), (23, [543, 559, 575]), (24, [360, 361, 362, 363, 364, 365, 366, 367, 376, 377, 378, 379, 380, 381, 382, 383]), (25, [425, 426, 427, 429, 430, 431, 441, 442, 443, 445, 446, 447]), (26, [490, 491, 494, 495, 506, 507, 510, 511]), (27, [559, 575]), (28, [380, 381, 382, 383]), (29, [445, 446, 447]), (30, [510, 511]), (31, [575]), (32, [608, 609, 610, 611, 612, 613, 614, 615, 616, 617, 618, 619, 620, 621, 622, 623, 624, 625, 626, 627, 628, 629, 630, 631, 632, 633, 634, 635, 636, 637, 638, 639]), (33, [677, 678, 679, 681, 682, 683, 685, 686, 687, 693, 694, 695, 697, 698, 699, 701, 702, 703]), (34, [746, 747, 750, 751, 762, 763, 766, 767]), (35, [815, 831]), (36, [612, 613, 614, 615, 616, 617, 618, 619, 620, 621, 622, 623, 628, 629, 630, 631, 632, 633, 634, 635, 636, 637, 638, 639]), (37, [677, 678, 679, 681, 682, 683, 685, 686, 687, 693, 694, 695, 697, 698, 699, 701, 702, 703]), (38, [746, 747, 750, 751, 762, 763, 766, 767]), (39, [815, 831]), (40, [616, 617, 618, 619, 620, 621, 622, 623, 632, 633, 634, 635, 636, 637, 638, 639]), (41, [681, 682, 683, 685, 686, 687, 697, 698, 699, 701, 702, 703]), (42, [746, 747, 750, 751, 762, 763, 766, 767]), (43, [815, 831]), (44, [636, 637, 638, 639]), (45, [701, 702, 703]), (46, [766, 767]), (47, [831]), (48, [880, 881, 882, 883, 884, 885, 886, 887, 888, 889, 890, 891, 892, 893, 894, 895]), (49, [949, 950, 951, 953, 954, 955, 957, 958, 959]), (50, [1018, 1019, 1022, 1023]), (51, [1087]), (52, [884, 885, 886, 887, 888, 889, 890, 891, 892, 893, 894, 895]), (53, [949, 950, 951, 953, 954, 955, 957, 958, 959]), (54, [1018, 1019, 1022, 1023]), (55, [1087]), (56, [888, 889, 890, 891, 892, 893, 894, 895]), (57, [953, 954, 955, 957, 958, 959]), (58, [1018, 1019, 1022, 1023]), (59, [1087]), (60, [892, 893, 894, 895]), (61, [957, 958, 959]), (62, [1022, 1023]), (63, [1087]), (64, [64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127]), (65, [133, 134, 135, 137, 138, 139, 141, 142, 143, 149, 150, 151, 153, 154, 155, 157, 158, 159, 165, 166, 167, 169, 170, 171, 173, 174, 175, 181, 182, 183, 185, 186, 187, 189, 190, 191]), (66, [202, 203, 206, 207, 218, 219, 222, 223, 234, 235, 238, 239, 250, 251, 254, 255]), (67, [271, 287, 303, 319]), (68, [84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127]), (69, [149, 150, 151, 153, 154, 155, 157, 158, 159, 165, 166, 167, 169, 170, 171, 173, 174, 175, 181, 182, 183, 185, 186, 187, 189, 190, 191]), (70, [218, 219, 222, 223, 234, 235, 238, 239, 250, 251, 254, 255]), (71, [287, 303, 319]), (72, [104, 105, 106, 107, 108, 109, 110, 111, 120, 121, 122, 123, 124, 125, 126, 127]), (73, [169, 170, 171, 173, 174, 175, 185, 186, 187, 189, 190, 191]), (74, [234, 235, 238, 239, 250, 251, 254, 255]), (75, [303, 319]), (76, [124, 125, 126, 127]), (77, [189, 190, 191]), (78, [254, 255]), (79, [319]), (80, [336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383]), (81, [405, 406, 407, 409, 410, 411, 413, 414, 415, 421, 422, 423, 425, 426, 427, 429, 430, 431, 437, 438, 439, 441, 442, 443, 445, 446, 447]), (82, [474, 475, 478, 479, 490, 491, 494, 495, 506, 507, 510, 511]), (83, [543, 559, 575]), (84, [340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383]), (85, [405, 406, 407, 409, 410, 411, 413, 414, 415, 421, 422, 423, 425, 426, 427, 429, 430, 431, 437, 438, 439, 441, 442, 443, 445, 446, 447]), (86, [474, 475, 478, 479, 490, 491, 494, 495, 506, 507, 510, 511]), (87, [543, 559, 575]), (88, [360, 361, 362, 363, 364, 365, 366, 367, 376, 377, 378, 379, 380, 381, 382, 383]), (89, [425, 426, 427, 429, 430, 431, 441, 442, 443, 445, 446, 447]), (90, [490, 491, 494, 495, 506, 507, 510, 511]), (91, [559, 575]), (92, [380, 381, 382, 383]), (93, [445, 446, 447]), (94, [510, 511]), (95, [575]), (96, [608, 609, 610, 611, 612, 613, 614, 615, 616, 617, 618, 619, 620, 621, 622, 623, 624, 625, 626, 627, 628, 629, 630, 631, 632, 633, 634, 635, 636, 637, 638, 639]), (97, [677, 678, 679, 681, 682, 683, 685, 686, 687, 693, 694, 695, 697, 698, 699, 701, 702, 703]), (98, [746, 747, 750, 751, 762, 763, 766, 767]), (99, [815, 831]), (100, [612, 613, 614, 615, 616, 617, 618, 619, 620, 621, 622, 623, 628, 629, 630, 631, 632, 633, 634, 635, 636, 637, 638, 639]), (101, [677, 678, 679, 681, 682, 683, 685, 686, 687, 693, 694, 695, 697, 698, 699, 701, 702, 703]), (102, [746, 747, 750, 751, 762, 763, 766, 767]), (103, [815, 831]), (104, [616, 617, 618, 619, 620, 621, 622, 623, 632, 633, 634, 635, 636, 637, 638, 639]), (105, [681, 682, 683, 685, 686, 687, 697, 698, 699, 701, 702, 703]), (106, [746, 747, 750, 751, 762, 763, 766, 767]), (107, [815, 831]), (108, [636, 637, 638, 639]), (109, [701, 702, 703]), (110, [766, 767]), (111, [831]), (112, [880, 881, 882, 883, 884, 885, 886, 887, 888, 889, 890, 891, 892, 893, 894, 895]), (113, [949, 950, 951, 953, 954, 955, 957, 958, 959]), (114, [1018, 1019, 1022, 1023]), (115, [1087]), (116, [884, 885, 886, 887, 888, 889, 890, 891, 892, 893, 894, 895]), (117, [949, 950, 951, 953, 954, 955, 957, 958, 959]), (118, [1018, 1019, 1022, 1023]), (119, [1087]), (120, [888, 889, 890, 891, 892, 893, 894, 895]), (121, [953, 954, 955, 957, 958, 959]), (122, [1018, 1019, 1022, 1023]), (123, [1087]), (124, [892, 893, 894, 895]), (125, [957, 958, 959]), (126, [1022, 1023]), (127, [1087]), (133, [149, 150, 151, 153, 154, 155, 157, 158, 159, 165, 166, 167, 169, 170, 171, 173, 174, 175, 181, 182, 183, 185, 186, 187, 189, 190, 191]), (134, [218, 219, 222, 223, 234, 235, 238, 239, 250, 251, 254, 255]), (135, [287, 303, 319]), (137, [169, 170, 171, 173, 174, 175, 185, 186, 187, 189, 190, 191]), (138, [234, 235, 238, 239, 250, 251, 254, 255]), (139, [303, 319]), (141, [189, 190, 191]), (142, [254, 255]), (143, [319]), (149, [405, 406, 407, 409, 410, 411, 413, 414, 415, 421, 422, 423, 425, 426, 427, 429, 430, 431, 437, 438, 439, 441, 442, 443, 445, 446, 447]), (150, [474, 475, 478, 479, 490, 491, 494, 495, 506, 507, 510, 511]), (151, [543, 559, 575]), (153, [425, 426, 427, 429, 430, 431, 441, 442, 443, 445, 446, 447]), (154, [490, 491, 494, 495, 506, 507, 510, 511]), (155, [559, 575]), (157, [445, 446, 447]), (158, [510, 511]), (159, [575]), (165, [677, 678, 679, 681, 682, 683, 685, 686, 687, 693, 694, 695, 697, 698, 699, 701, 702, 703]), (166, [746, 747, 750, 751, 762, 763, 766, 767]), (167, [815, 831]), (169, [681, 682, 683, 685, 686, 687, 697, 698, 699, 701, 702, 703]), (170, [746, 747, 750, 751, 762, 763, 766, 767]), (171, [815, 831]), (173, [701, 702, 703]), (174, [766, 767]), (175, [831]), (181, [949, 950, 951, 953, 954, 955, 957, 958, 959]), (182, [1018, 1019, 1022, 1023]), (183, [1087]), (185, [953, 954, 955, 957, 958, 959]), (186, [1018, 1019, 1022, 1023]), (187, [1087]), (189, [957, 958, 959]), (190, [1022, 1023]), (191, [1087]), (202, [234, 235, 238, 239, 250, 251, 254, 255]), (203, [303, 319]), (206, [254, 255]), (207, [319]), (218, [490, 491, 494, 495, 506, 507, 510, 511]), (219, [559, 575]), (222, [510, 511]), (223, [575]), (234, [746, 747, 750, 751, 762, 763, 766, 767]), (235, [815, 831]), (238, [766, 767]), (239, [831]), (250, [1018, 1019, 1022, 1023]), (251, [1087]), (254, [1022, 1023]), (255, [1087]), (271, [319]), (287, [575]), (303, [831]), (319, [1087]), (336, [336, 340, 344, 348, 352, 356, 360, 364, 368, 372, 376, 380]), (337, []), (338, []), (339, []), (340, [340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383]), (341, [405, 406, 407, 409, 410, 411, 413, 414, 415, 421, 422, 423, 425, 426, 427, 429, 430, 431, 437, 438, 439, 441, 442, 443, 445, 446, 447]), (342, [474, 475, 478, 479, 490, 491, 494, 495, 506, 507, 510, 511]), (343, [543, 559, 575]), (344, [360, 361, 362, 363, 364, 365, 366, 367, 376, 377, 378, 379, 380, 381, 382, 383]), (345, [425, 426, 427, 429, 430, 431, 441, 442, 443, 445, 446, 447]), (346, [490, 491, 494, 495, 506, 507, 510, 511]), (347, [559, 575]), (348, [380, 381, 382, 383]), (349, [445, 446, 447]), (350, [510, 511]), (351, [575]), (352, [608, 612, 616, 620, 624, 628, 632, 636]), (353, []), (354, []), (355, []), (356, [612, 613, 614, 615, 616, 617, 618, 619, 620, 621, 622, 623, 628, 629, 630, 631, 632, 633, 634, 635, 636, 637, 638, 639]), (357, [677, 678, 679, 681, 682, 683, 685, 686, 687, 693, 694, 695, 697, 698, 699, 701, 702, 703]), (358, [746, 747, 750, 751, 762, 763, 766, 767]), (359, [815, 831]), (360, [616, 617, 618, 619, 620, 621, 622, 623, 632, 633, 634, 635, 636, 637, 638, 639]), (361, [681, 682, 683, 685, 686, 687, 697, 698, 699, 701, 702, 703]), (362, [746, 747, 750, 751, 762, 763, 766, 767]), (363, [815, 831]), (364, [636, 637, 638, 639]), (365, [701, 702, 703]), (366, [766, 767]), (367, [831]), (368, [880, 884, 888, 892]), (369, []), (370, []), (371, []), (372, [884, 885, 886, 887, 888, 889, 890, 891, 892, 893, 894, 895]), (373, [949, 950, 951, 953, 954, 955, 957, 958, 959]), (374, [1018, 1019, 1022, 1023]), (375, [1087]), (376, [888, 889, 890, 891, 892, 893, 894, 895]), (377, [953, 954, 955, 957, 958, 959]), (378, [1018, 1019, 1022, 1023]), (379, [1087]), (380, [892, 893, 894, 895]), (381, [957, 958, 959]), (382, [1022, 1023]), (383, [1087]), (405, [405, 406, 407, 409, 410, 411, 413, 414, 415, 421, 422, 423, 425, 426, 427, 429, 430, 431, 437, 438, 439, 441, 442, 443, 445, 446, 447]), (406, [474, 475, 478, 479, 490, 491, 494, 495, 506, 507, 510, 511]), (407, [543, 559, 575]), (409, [425, 426, 427, 429, 430, 431, 441, 442, 443, 445, 446, 447]), (410, [490, 491, 494, 495, 506, 507, 510, 511]), (411, [559, 575]), (413, [445, 446, 447]), (414, [510, 511]), (415, [575]), (421, [677, 678, 679, 681, 682, 683, 685, 686, 687, 693, 694, 695, 697, 698, 699, 701, 702, 703]), (422, [746, 747, 750, 751, 762, 763, 766, 767]), (423, [815, 831]), (425, [681, 682, 683, 685, 686, 687, 697, 698, 699, 701, 702, 703]), (426, [746, 747, 750, 751, 762, 763, 766, 767]), (427, [815, 831]), (429, [701, 702, 703]), (430, [766, 767]), (431, [831]), (437, [949, 950, 951, 953, 954, 955, 957, 958, 959]), (438, [1018, 1019, 1022, 1023]), (439, [1087]), (441, [953, 954, 955, 957, 958, 959]), (442, [1018, 1019, 1022, 1023]), (443, [1087]), (445, [957, 958, 959]), (446, [1022, 1023]), (447, [1087]), (474, [490, 491, 494, 495, 506, 507, 510, 511]), (475, [559, 575]), (478, [510, 511]), (479, [575]), (490, [746, 747, 750, 751, 762, 763, 766, 767]), (491, [815, 831]), (494, [766, 767]), (495, [831]), (506, [1018, 1019, 1022, 1023]), (507, [1087]), (510, [1022, 1023]), (511, [1087]), (543, [575]), (559, [831]), (575, [1087]), (608, [608, 612, 616, 620, 624, 628, 632, 636]), (609, []), (610, []), (611, []), (612, [612, 613, 616, 617, 620, 621, 628, 629, 632, 633, 636, 637]), (613, [677, 681, 685, 693, 697, 701]), (614, []), (615, []), (616, [616, 617, 618, 619, 620, 621, 622, 623, 632, 633, 634, 635, 636, 637, 638, 639]), (617, [681, 682, 683, 685, 686, 687, 697, 698, 699, 701, 702, 703]), (618, [746, 747, 750, 751, 762, 763, 766, 767]), (619, [815, 831]), (620, [636, 637, 638, 639]), (621, [701, 702, 703]), (622, [766, 767]), (623, [831]), (624, [880, 884, 888, 892]), (625, []), (626, []), (627, []), (628, [884, 885, 888, 889, 892, 893]), (629, [949, 953, 957]), (630, []), (631, []), (632, [888, 889, 890, 891, 892, 893, 894, 895]), (633, [953, 954, 955, 957, 958, 959]), (634, [1018, 1019, 1022, 1023]), (635, [1087]), (636, [892, 893, 894, 895]), (637, [957, 958, 959]), (638, [1022, 1023]), (639, [1087]), (677, [677, 681, 685, 693, 697, 701]), (678, []), (679, []), (681, [681, 682, 683, 685, 686, 687, 697, 698, 699, 701, 702, 703]), (682, [746, 747, 750, 751, 762, 763, 766, 767]), (683, [815, 831]), (685, [701, 702, 703]), (686, [766, 767]), (687, [831]), (693, [949, 953, 957]), (694, []), (695, []), (697, [953, 954, 955, 957, 958, 959]), (698, [1018, 1019, 1022, 1023]), (699, [1087]), (701, [957, 958, 959]), (702, [1022, 1023]), (703, [1087]), (746, [746, 747, 750, 751, 762, 763, 766, 767]), (747, [815, 831]), (750, [766, 767]), (751, [831]), (762, [1018, 1019, 1022, 1023]), (763, [1087]), (766, [1022, 1023]), (767, [1087]), (815, [831]), (831, [1087]), (880, [880, 884, 888, 892]), (881, []), (882, []), (883, []), (884, [884, 885, 888, 889, 892, 893]), (885, [949, 953, 957]), (886, []), (887, []), (888, [888, 889, 890, 892, 893, 894]), (889, [953, 954, 957, 958]), (890, [1018, 1022]), (891, []), (892, [892, 893, 894, 895]), (893, [957, 958, 959]), (894, [1022, 1023]), (895, [1087]), (949, [949, 953, 957]), (950, []), (951, []), (953, [953, 954, 957, 958]), (954, [1018, 1022]), (955, []), (957, [957, 958, 959]), (958, [1022, 1023]), (959, [1087]), (1018, [1018, 1022]), (1019, []), (1022, [1022, 1023]), (1023, [1087]), (1087, [1087])]

def T : ℕ → ℕ → ℕ
  | 0 => acc
  | j + 1 => fun s => ((((D.find? (·.1 == s)).map (·.2)).getD []).map (T j)).sum

def I0 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63]


set_option maxRecDepth 100000 in
theorem hD : ∀ p ∈ D, ((List.range 64).map (f p.1)).filter (fun t => t != 1088) = p.2 := by decide +kernel

set_option maxRecDepth 100000 in
theorem hcl : ∀ p ∈ D, ∀ t ∈ p.2, t ∈ D.map Prod.fst := by decide +kernel

set_option maxRecDepth 100000 in
theorem hfd : ∀ k < 64, f 1088 k = 1088 := by decide +kernel

set_option maxRecDepth 100000 in
theorem hI : ((List.range 64).map ι).filter (fun t => t != 1088) = I0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem hIcl : ∀ t ∈ I0, t ∈ D.map Prod.fst := by decide +kernel

theorem hacc : acc 1088 = 0 := by decide

set_option maxRecDepth 100000 in
theorem hT0 : ∀ p ∈ D, acc p.1 = T 0 p.1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem hT : ∀ j < 13, ∀ p ∈ D, (p.2.map (T j)).sum = T (j + 1) p.1 := by decide +kernel

theorem V_eq : ∀ j ≤ 13, ∀ p ∈ D, (W f 64)^[j] acc p.1 = T j p.1 :=
  iter_table f 64 1088 D hD hcl hfd acc hacc T hT0 13 hT

theorem sum_I0 (g : ℕ → ℕ) (hg : g 1088 = 0) : ∑ k ∈ range 64, g (ι k) = (I0.map g).sum := by
  rw [sum_range_list, ← hI, list_sum_filter _ _ _ hg, List.map_map]
  rfl

theorem a_list (m : ℕ) : a (m + 1) = (I0.map ((W f 64)^[m] acc)).sum := by
  rw [a_succ, sum_I0 _ (iter_dead f 64 1088 hfd acc hacc m)]

theorem a_val (m : ℕ) (hm : m ≤ 13) : a (m + 1) = (I0.map (T m)).sum := by
  rw [a_list]
  congr 1
  apply List.map_congr_left
  intro t ht
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (hIcl t ht)
  exact V_eq m hm q hq

theorem hv1 : a 1 = 64 := by
  rw [a_val 0 (by norm_num)]
  decide +kernel

theorem hv2 : a 2 = 707 := by
  rw [a_val 1 (by norm_num)]
  decide +kernel

theorem hv3 : a 3 = 3471 := by
  rw [a_val 2 (by norm_num)]
  decide +kernel

theorem hv4 : a 4 = 12311 := by
  rw [a_val 3 (by norm_num)]
  decide +kernel

theorem hv5 : a 5 = 36028 := by
  rw [a_val 4 (by norm_num)]
  decide +kernel

theorem hv6 : a 6 = 92734 := by
  rw [a_val 5 (by norm_num)]
  decide +kernel

theorem hv7 : a 7 = 217144 := by
  rw [a_val 6 (by norm_num)]
  decide +kernel

theorem hv8 : a 8 = 471994 := by
  rw [a_val 7 (by norm_num)]
  decide +kernel

theorem hv9 : a 9 = 965172 := by
  rw [a_val 8 (by norm_num)]
  decide +kernel

theorem hv10 : a 10 = 1874532 := by
  rw [a_val 9 (by norm_num)]
  decide +kernel

theorem hv11 : a 11 = 3482781 := by
  rw [a_val 10 (by norm_num)]
  decide +kernel

theorem hv12 : a 12 = 6225291 := by
  rw [a_val 11 (by norm_num)]
  decide +kernel

theorem hv13 : a 13 = 10754192 := by
  rw [a_val 12 (by norm_num)]
  decide +kernel

theorem hv14 : a 14 = 18022648 := by
  rw [a_val 13 (by norm_num)]
  decide +kernel

def P : List (ℕ × ℕ) := [(1, 10), (45, 8), (210, 6), (210, 4), (45, 2), (1, 0)]
def Q : List (ℕ × ℕ) := [(10, 9), (120, 7), (252, 5), (120, 3), (10, 1)]

theorem lin_T (L : List (ℕ × ℕ)) (hL : ∀ q ∈ L, 3 + q.2 ≤ 13) (p : ℕ × List ℕ) (hp : p ∈ D) :
    lin (fun j => (W f 64)^[j] acc) L 3 p.1 = (L.map fun q => q.1 * T (3 + q.2) p.1).sum := by
  unfold lin
  congr 1
  apply List.map_congr_left
  intro q hq
  dsimp only
  rw [V_eq _ (hL q hq) p hp]

set_option maxRecDepth 100000 in
theorem base : ∀ p ∈ D, lin (fun j => (W f 64)^[j] acc) P 3 p.1 = lin (fun j => (W f 64)^[j] acc) Q 3 p.1 := by
  intro p hp
  rw [lin_T P (by decide) p hp, lin_T Q (by decide) p hp]
  revert p
  decide +kernel

theorem lin_dead (L : List (ℕ × ℕ)) (m : ℕ) : lin (fun j => (W f 64)^[j] acc) L m 1088 = 0 := by
  unfold lin
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
  dsimp only
  rw [iter_dead f 64 1088 hfd acc hacc, mul_zero]

theorem urec (m : ℕ) (hm : 3 ≤ m) :
    (P.map fun q => q.1 * a (m + q.2 + 1)).sum = (Q.map fun q => q.1 * a (m + q.2 + 1)).sum := by
  simp only [a_succ]
  rw [TMEngine2.lin_sum (fun j => (W f 64)^[j] acc) ι 64 P m, TMEngine2.lin_sum (fun j => (W f 64)^[j] acc) ι 64 Q m,
    sum_I0 _ (lin_dead P m), sum_I0 _ (lin_dead Q m)]
  congr 1
  apply List.map_congr_left
  intro t ht
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (hIcl t ht)
  exact rec_lift f 64 1088 D hD hcl hfd acc hacc P Q 3 base m hm q hq

theorem closed (n : ℕ) (hn : 3 ≤ n) : (a n : ℚ) = (1 / 8640) * ((n : ℕ) : ℚ) ^ 9 + (1 / 320) * ((n : ℕ) : ℚ) ^ 8 + (503 / 10080) * ((n : ℕ) : ℚ) ^ 7 + (659 / 1440) * ((n : ℕ) : ℚ) ^ 6 + (3013 / 960) * ((n : ℕ) : ℚ) ^ 5 + (37141 / 2880) * ((n : ℕ) : ℚ) ^ 4 + (106019 / 2160) * ((n : ℕ) : ℚ) ^ 3 - (18977 / 720) * ((n : ℕ) : ℚ) ^ 2 + (2711 / 70) * ((n : ℕ) : ℚ) - 6 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases (show n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ 14 ≤ n by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hbig
    · rw [hv3]; norm_num
    · rw [hv4]; norm_num
    · rw [hv5]; norm_num
    · rw [hv6]; norm_num
    · rw [hv7]; norm_num
    · rw [hv8]; norm_num
    · rw [hv9]; norm_num
    · rw [hv10]; norm_num
    · rw [hv11]; norm_num
    · rw [hv12]; norm_num
    · rw [hv13]; norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
      have hr := urec m (by omega)
      simp only [P, Q, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_assoc, Nat.reduceAdd] at hr
      have hq : (a (m + 11) : ℚ) = 10 * (a (m + 10) : ℚ) - 45 * (a (m + 9) : ℚ) + 120 * (a (m + 8) : ℚ) - 210 * (a (m + 7) : ℚ) + 252 * (a (m + 6) : ℚ) - 210 * (a (m + 5) : ℚ) + 120 * (a (m + 4) : ℚ) - 45 * (a (m + 3) : ℚ) + 10 * (a (m + 2) : ℚ) - (a (m + 1) : ℚ) := by
        have := congrArg (fun t : ℕ => (t : ℚ)) hr
        push_cast at this
        linarith
      rw [hq, ih (m + 1) (by omega) (by omega), ih (m + 2) (by omega) (by omega), ih (m + 3) (by omega) (by omega), ih (m + 4) (by omega) (by omega), ih (m + 5) (by omega) (by omega), ih (m + 6) (by omega) (by omega), ih (m + 7) (by omega) (by omega), ih (m + 8) (by omega) (by omega), ih (m + 9) (by omega) (by omega), ih (m + 10) (by omega) (by omega)]
      push_cast
      ring

end A223963P

theorem OMA.solution : type_of% @OMA.S_oeis_a223963.main := by
  open A223963P OMA.S_oeis_a223963 PowerSeries in
  refine ⟨fun n hn => ?_, ?_, fun n hn => closed n (by omega)⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 13 := ⟨n - 13, by omega⟩
    rw [show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega, show m + 13 - 3 = m + 10 by omega, show m + 13 - 4 = m + 9 by omega, show m + 13 - 5 = m + 8 by omega, show m + 13 - 6 = m + 7 by omega, show m + 13 - 7 = m + 6 by omega, show m + 13 - 8 = m + 5 by omega, show m + 13 - 9 = m + 4 by omega, show m + 13 - 10 = m + 3 by omega]
    have key : (a (m + 13) : ℚ) = 10 * (a (m + 12) : ℚ) - 45 * (a (m + 11) : ℚ) + 120 * (a (m + 10) : ℚ) - 210 * (a (m + 9) : ℚ) + 252 * (a (m + 8) : ℚ) - 210 * (a (m + 7) : ℚ) + 120 * (a (m + 6) : ℚ) - 45 * (a (m + 5) : ℚ) + 10 * (a (m + 4) : ℚ) - (a (m + 3) : ℚ) := by
      rw [closed (m + 13) (by omega), closed (m + 12) (by omega), closed (m + 11) (by omega), closed (m + 10) (by omega), closed (m + 9) (by omega), closed (m + 8) (by omega), closed (m + 7) (by omega), closed (m + 6) (by omega), closed (m + 5) (by omega), closed (m + 4) (by omega), closed (m + 3) (by omega)]
      push_cast
      ring
    exact_mod_cast key
  · unfold G
    rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
    set Fs := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) with hFs
    rw [show Fs * (1 - X) ^ 10 = Fs - 10 * (Fs * X ^ 1) + 45 * (Fs * X ^ 2) - 120 * (Fs * X ^ 3) + 210 * (Fs * X ^ 4) - 252 * (Fs * X ^ 5) + 210 * (Fs * X ^ 6) - 120 * (Fs * X ^ 7) + 45 * (Fs * X ^ 8) - 10 * (Fs * X ^ 9) + (Fs * X ^ 10) by ring]
    rw [show (X * (64 + 67 * X - 719 * X ^ 2 + 1736 * X ^ 3 - 2287 * X ^ 4 + 2271 * X ^ 5 - 2070 * X ^ 6 + 1632 * X ^ 7 - 910 * X ^ 8 + 311 * X ^ 9 - 58 * X ^ 10 + 5 * X ^ 11) : PowerSeries ℚ) = 64 * X ^ 1 + 67 * X ^ 2 - 719 * X ^ 3 + 1736 * X ^ 4 - 2287 * X ^ 5 + 2271 * X ^ 6 - 2070 * X ^ 7 + 1632 * X ^ 8 - 910 * X ^ 9 + 311 * X ^ 10 - 58 * X ^ 11 + 5 * X ^ 12 by ring]
    rw [show (2287 : PowerSeries ℚ) = C (2287 : ℚ) from (map_ofNat C 2287).symm, show (2271 : PowerSeries ℚ) = C (2271 : ℚ) from (map_ofNat C 2271).symm, show (2070 : PowerSeries ℚ) = C (2070 : ℚ) from (map_ofNat C 2070).symm, show (1736 : PowerSeries ℚ) = C (1736 : ℚ) from (map_ofNat C 1736).symm, show (1632 : PowerSeries ℚ) = C (1632 : ℚ) from (map_ofNat C 1632).symm, show (910 : PowerSeries ℚ) = C (910 : ℚ) from (map_ofNat C 910).symm, show (719 : PowerSeries ℚ) = C (719 : ℚ) from (map_ofNat C 719).symm, show (311 : PowerSeries ℚ) = C (311 : ℚ) from (map_ofNat C 311).symm, show (252 : PowerSeries ℚ) = C (252 : ℚ) from (map_ofNat C 252).symm, show (210 : PowerSeries ℚ) = C (210 : ℚ) from (map_ofNat C 210).symm, show (120 : PowerSeries ℚ) = C (120 : ℚ) from (map_ofNat C 120).symm, show (67 : PowerSeries ℚ) = C (67 : ℚ) from (map_ofNat C 67).symm, show (64 : PowerSeries ℚ) = C (64 : ℚ) from (map_ofNat C 64).symm, show (58 : PowerSeries ℚ) = C (58 : ℚ) from (map_ofNat C 58).symm, show (45 : PowerSeries ℚ) = C (45 : ℚ) from (map_ofNat C 45).symm, show (10 : PowerSeries ℚ) = C (10 : ℚ) from (map_ofNat C 10).symm, show (5 : PowerSeries ℚ) = C (5 : ℚ) from (map_ofNat C 5).symm]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow]
    simp only [coeff_mul_X_pow', hFs, coeff_mk]
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ 13 ≤ n by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hbig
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
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 13 := ⟨n - 13, by omega⟩
      simp only [show m + 13 ≠ 0 by omega, show 1 ≤ m + 13 by omega, show m + 13 - 1 = m + 12 by omega, show m + 12 ≠ 0 by omega, show 2 ≤ m + 13 by omega, show m + 13 - 2 = m + 11 by omega, show m + 11 ≠ 0 by omega, show 3 ≤ m + 13 by omega, show m + 13 - 3 = m + 10 by omega, show m + 10 ≠ 0 by omega, show 4 ≤ m + 13 by omega, show m + 13 - 4 = m + 9 by omega, show m + 9 ≠ 0 by omega, show 5 ≤ m + 13 by omega, show m + 13 - 5 = m + 8 by omega, show m + 8 ≠ 0 by omega, show 6 ≤ m + 13 by omega, show m + 13 - 6 = m + 7 by omega, show m + 7 ≠ 0 by omega, show 7 ≤ m + 13 by omega, show m + 13 - 7 = m + 6 by omega, show m + 6 ≠ 0 by omega, show 8 ≤ m + 13 by omega, show m + 13 - 8 = m + 5 by omega, show m + 5 ≠ 0 by omega, show 9 ≤ m + 13 by omega, show m + 13 - 9 = m + 4 by omega, show m + 4 ≠ 0 by omega, show 10 ≤ m + 13 by omega, show m + 13 - 10 = m + 3 by omega, show m + 3 ≠ 0 by omega, show m + 13 ≠ 1 by omega, show m + 13 ≠ 2 by omega, show m + 13 ≠ 3 by omega, show m + 13 ≠ 4 by omega, show m + 13 ≠ 5 by omega, show m + 13 ≠ 6 by omega, show m + 13 ≠ 7 by omega, show m + 13 ≠ 8 by omega, show m + 13 ≠ 9 by omega, show m + 13 ≠ 10 by omega, show m + 13 ≠ 11 by omega, show m + 13 ≠ 12 by omega, if_true, if_false]
      rw [closed (m + 13) (by omega), closed (m + 12) (by omega), closed (m + 11) (by omega), closed (m + 10) (by omega), closed (m + 9) (by omega), closed (m + 8) (by omega), closed (m + 7) (by omega), closed (m + 6) (by omega), closed (m + 5) (by omega), closed (m + 4) (by omega), closed (m + 3) (by omega)]
      push_cast
      ring
