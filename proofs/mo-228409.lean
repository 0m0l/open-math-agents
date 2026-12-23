import OMAStatements.S_mo_228409
import Mathlib

open OMA.S_mo_228409

namespace OMA.P_mo_228409

open Finset

theorem cr_mul_zero {R : Type} (cr : CRing R) (a : R) : cr.mul a cr.zero = cr.zero := by
  have h : cr.add (cr.mul a cr.zero) (cr.mul a cr.zero) = cr.mul a cr.zero := by
    rw [← cr.left_distrib, cr.zero_add]
  have h2 : cr.add (cr.add (cr.mul a cr.zero) (cr.mul a cr.zero)) (cr.neg (cr.mul a cr.zero)) =
      cr.add (cr.mul a cr.zero) (cr.neg (cr.mul a cr.zero)) := by rw [h]
  rw [cr.add_assoc, cr.add_neg, cr.add_comm _ cr.zero, cr.zero_add] at h2
  exact h2

theorem foldl_zero {R : Type} (cr : CRing R) {m : Nat} (l : List (Fin m)) (acc : R) :
    l.foldl (fun acc _ => cr.add acc cr.zero) acc = acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons]
    rw [show cr.add acc cr.zero = acc by rw [cr.add_comm, cr.zero_add]]
    exact ih acc

theorem finSum_zero {R : Type} (cr : CRing R) {m : Nat} (f : Fin m → R)
    (hf : ∀ i, f i = cr.zero) : finSum cr f = cr.zero := by
  have : f = fun _ => cr.zero := funext hf
  subst this
  exact foldl_zero cr _ _

theorem part1 : ∀ (R : Type) (cr : CRing R) (b1 b2 t : Nat) (x1 x2 x3 : R)
      (F : FreeComplex3 cr b1 b2 t) (M : KoszulChainMap3 x1 x2 x3 F),
      ∃ C : FreeComplex3 cr (t + 3) (b2 + 3) b1,
        (∀ k : Fin t, C.d1 ⟨k.1, by omega⟩ = M.a3 k ⟨0, by omega⟩) ∧
        C.d1 ⟨t, by omega⟩ = x3 ∧
        C.d1 ⟨t + 1, by omega⟩ = cr.neg x2 ∧
        C.d1 ⟨t + 2, by omega⟩ = x1 := by
  intro R cr b1 b2 t x1 x2 x3 F M
  refine ⟨{ d1 := fun i => if h : i.1 < t then M.a3 ⟨i.1, h⟩ ⟨0, by omega⟩
                else if i.1 = t then x3 else if i.1 = t + 1 then cr.neg x2 else x1
            d2 := fun _ _ => cr.zero
            d3 := fun _ _ => cr.zero
            d1_d2 := fun j => finSum_zero cr _ (fun i => cr_mul_zero cr _)
            d2_d3 := fun i k => finSum_zero cr _ (fun j => cr_mul_zero cr _) }, ?_, ?_, ?_, ?_⟩
  · intro k
    dsimp only
    rw [dif_pos k.2]
  · dsimp only
    rw [dif_neg (by omega), if_pos rfl]
  · dsimp only
    rw [dif_neg (by omega), if_neg (by omega), if_pos rfl]
  · dsimp only
    rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem part2a : ∀ (R : Type) (cr : CRing R) (x1 x2 x3 : R) (I J : Ideal cr),
      DirectlyLinked cr x1 x2 x3 I J → DirectlyLinked cr x1 x2 x3 J I :=
  fun _ _ _ _ _ _ _ h => ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.2, h.2.2.2.1⟩

theorem part2b : ∀ (R : Type) (cr : CRing R) (K I I' : Ideal cr),
      idealSub I I' → ∀ r, colonMem K I' r → colonMem K I r :=
  fun _ _ _ _ _ hs _ hr j hj => hr j (hs j hj)

/-! ## The power series ring -/

def padd (f g : Poly3) : Poly3 := fun a b c => f a b c + g a b c
def pneg (f : Poly3) : Poly3 := fun a b c => - f a b c
def pzero : Poly3 := fun _ _ _ => 0

theorem poly_ext {f g : Poly3} (h : ∀ a b c, f a b c = g a b c) : f = g :=
  funext fun a => funext fun b => funext fun c => h a b c

theorem foldl_eq_sum (l : List ℕ) (h : ℕ → ℤ) (init : ℤ) :
    l.foldl (fun acc i => acc + h i) init = init + (l.map h).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x l ih => simp [ih, add_assoc]

theorem list_range_sum (n : ℕ) (h : ℕ → ℤ) :
    ((List.range n).map h).sum = ∑ i ∈ range n, h i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem mul_eq (f g : Poly3) (a b c : ℕ) :
    poly3Mul f g a b c = ∑ i ∈ range (a+1), ∑ j ∈ range (b+1), ∑ k ∈ range (c+1),
      f i j k * g (a-i) (b-j) (c-k) := by
  unfold poly3Mul
  simp only [foldl_eq_sum, list_range_sum, zero_add]

noncomputable def toPS (f : Poly3) : PowerSeries (PowerSeries (PowerSeries ℤ)) :=
  PowerSeries.mk fun a => PowerSeries.mk fun b => PowerSeries.mk fun c => f a b c

theorem coeff_toPS (f : Poly3) (a b c : ℕ) :
    PowerSeries.coeff c (PowerSeries.coeff b (PowerSeries.coeff a (toPS f))) = f a b c := by
  simp [toPS]

theorem toPS_inj {f g : Poly3} (h : toPS f = toPS g) : f = g := by
  apply poly_ext
  intro a b c
  rw [← coeff_toPS f, ← coeff_toPS g, h]

theorem toPS_mul (f g : Poly3) : toPS (poly3Mul f g) = toPS f * toPS g := by
  ext a b c
  rw [coeff_toPS, mul_eq]
  simp only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sum,
    coeff_toPS]

theorem toPS_add (f g : Poly3) : toPS (padd f g) = toPS f + toPS g := by
  ext a b c
  simp [coeff_toPS, padd]

theorem toPS_one : toPS (mon3 0 0 0) = 1 := by
  ext a b c
  rw [coeff_toPS]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;>
    simp [ha, hb, hc, mon3, PowerSeries.coeff_one]

def PR : CRing Poly3 where
  zero := pzero
  one := mon3 0 0 0
  add := padd
  neg := pneg
  mul := poly3Mul
  add_assoc a b c := poly_ext fun x y z => by simp [padd, add_assoc]
  add_comm a b := poly_ext fun x y z => by simp [padd, add_comm]
  zero_add a := poly_ext fun x y z => by simp [padd, pzero]
  add_neg a := poly_ext fun x y z => by simp [padd, pneg, pzero]
  mul_assoc a b c := toPS_inj (by rw [toPS_mul, toPS_mul, toPS_mul, toPS_mul, mul_assoc])
  mul_comm a b := toPS_inj (by rw [toPS_mul, toPS_mul, mul_comm])
  one_mul a := toPS_inj (by rw [toPS_mul, toPS_one, one_mul])
  left_distrib a b c :=
    toPS_inj (by rw [toPS_mul, toPS_add, toPS_add, toPS_mul, toPS_mul, mul_add])

@[simp] theorem PR_add (f g : Poly3) (a b c : ℕ) : PR.add f g a b c = f a b c + g a b c := rfl
@[simp] theorem PR_zero (a b c : ℕ) : PR.zero a b c = 0 := rfl
theorem PR_mul : PR.mul = poly3Mul := rfl

theorem foldl_padd {m : ℕ} (l : List (Fin m)) (f : Fin m → Poly3) (init : Poly3) (a b c : ℕ) :
    (l.foldl (fun acc i => PR.add acc (f i)) init) a b c =
      init a b c + (l.map (fun i => f i a b c)).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x l ih => simp [ih, add_assoc]

theorem finSum_apply {m : ℕ} (f : Fin m → Poly3) (a b c : ℕ) :
    finSum PR f a b c = ∑ i, f i a b c := by
  unfold finSum
  rw [foldl_padd, Fin.sum_univ_def]
  simp

theorem sum_ind (n e : ℕ) (h : ℕ → ℤ) :
    ∑ k ∈ range (n+1), h k * (if n - k = e then 1 else 0) = if e ≤ n then h (n - e) else 0 := by
  split_ifs with he
  · rw [Finset.sum_eq_single (n - e)]
    · simp [Nat.sub_sub_self he]
    · intro k hk hne
      simp only [Finset.mem_range] at hk
      have : n - k ≠ e := by omega
      simp [this]
    · intro h'
      simp only [Finset.mem_range] at h'
      omega
  · apply Finset.sum_eq_zero
    intro k hk
    simp only [Finset.mem_range] at hk
    have : n - k ≠ e := by omega
    simp [this]

theorem mul_mon (f : Poly3) (e1 e2 e3 a b c : ℕ) :
    poly3Mul f (mon3 e1 e2 e3) a b c =
      if e1 ≤ a ∧ e2 ≤ b ∧ e3 ≤ c then f (a - e1) (b - e2) (c - e3) else 0 := by
  rw [mul_eq]
  have key : ∀ i j k, f i j k * mon3 e1 e2 e3 (a-i) (b-j) (c-k) =
      ((f i j k * (if c - k = e3 then 1 else 0)) * (if b - j = e2 then 1 else 0)) *
        (if a - i = e1 then 1 else 0) := by
    intro i j k
    unfold mon3
    by_cases h1 : a - i = e1 <;> by_cases h2 : b - j = e2 <;> by_cases h3 : c - k = e3 <;>
      simp [h1, h2, h3]
  simp only [key]
  simp only [← Finset.sum_mul, sum_ind]
  simp only [ite_and]

theorem mul_ne_zero_supp (f g : Poly3) (a b c : ℕ) (h : poly3Mul f g a b c ≠ 0) :
    ∃ i j k, i ≤ a ∧ j ≤ b ∧ k ≤ c ∧ f i j k ≠ 0 ∧ g (a-i) (b-j) (c-k) ≠ 0 := by
  rw [mul_eq] at h
  by_contra hc
  push_neg at hc
  apply h
  apply Finset.sum_eq_zero; intro i hi
  apply Finset.sum_eq_zero; intro j hj
  apply Finset.sum_eq_zero; intro k hk
  simp only [Finset.mem_range] at hi hj hk
  by_cases hf : f i j k = 0
  · simp [hf]
  · simp [hc i j k (by omega) (by omega) (by omega) hf]

theorem mul_low (r f : Poly3) (a b c : ℕ)
    (h : ∀ i j k, i ≤ a → j ≤ b → k ≤ c → (i ≠ 0 ∨ j ≠ 0 ∨ k ≠ 0) →
      f (a-i) (b-j) (c-k) = 0) :
    poly3Mul r f a b c = r 0 0 0 * f a b c := by
  rw [mul_eq, Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro k hk hk0
        simp only [Finset.mem_range] at hk
        rw [h 0 0 k (by omega) (by omega) (by omega) (Or.inr (Or.inr hk0)), mul_zero]
      · intro h'; simp at h'
    · intro j hj hj0
      apply Finset.sum_eq_zero
      intro k hk
      simp only [Finset.mem_range] at hj hk
      rw [h 0 j k (by omega) (by omega) (by omega) (Or.inr (Or.inl hj0)), mul_zero]
    · intro h'; simp at h'
  · intro i hi hi0
    apply Finset.sum_eq_zero; intro j hj
    apply Finset.sum_eq_zero; intro k hk
    simp only [Finset.mem_range] at hi hj hk
    rw [h i j k (by omega) (by omega) (by omega) (Or.inl hi0), mul_zero]
  · intro h'; simp at h'

/-! ## Support predicates -/

def SP (P : ℕ → ℕ → ℕ → Prop) (x : Poly3) : Prop := ∀ a b c, x a b c ≠ 0 → P a b c

def UpC (P : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ a b c a' b' c', P a b c → P (a+a') (b+b') (c+c')

theorem SP_congr {P Q : ℕ → ℕ → ℕ → Prop} (h : ∀ a b c, P a b c ↔ Q a b c) (x : Poly3) :
    SP P x ↔ SP Q x :=
  ⟨fun hx a b c hne => (h a b c).mp (hx a b c hne), fun hx a b c hne => (h a b c).mpr (hx a b c hne)⟩

def spIdeal (P : ℕ → ℕ → ℕ → Prop) (hP : UpC P) : Ideal PR where
  mem := SP P
  zero_mem := fun _ _ _ h => absurd rfl h
  add_mem := by
    intro x y hx hy a b c h
    rw [PR_add] at h
    by_cases hx0 : x a b c = 0
    · exact hy a b c (by rw [hx0, zero_add] at h; exact h)
    · exact hx a b c hx0
  mul_mem_left := by
    intro r x hx a b c h
    obtain ⟨i, j, k, hi, hj, hk, _, hne⟩ := mul_ne_zero_supp r x a b c h
    have := hP _ _ _ i j k (hx _ _ _ hne)
    rwa [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj, Nat.sub_add_cancel hk] at this

def UE {m : ℕ} (E : Fin m → ℕ × ℕ × ℕ) (a b c : ℕ) : Prop :=
  ∃ i, (E i).1 ≤ a ∧ (E i).2.1 ≤ b ∧ (E i).2.2 ≤ c

open Classical in
noncomputable def selO {m : ℕ} (E : Fin m → ℕ × ℕ × ℕ) (a b c : ℕ) : Option (Fin m) :=
  if h : UE E a b c then some (Classical.choose h) else none

open Classical in
noncomputable def coefSel {m : ℕ} (E : Fin m → ℕ × ℕ × ℕ) (x : Poly3) (i : Fin m) : Poly3 :=
  fun a b c => if selO E (a + (E i).1) (b + (E i).2.1) (c + (E i).2.2) = some i then
    x (a + (E i).1) (b + (E i).2.1) (c + (E i).2.2) else 0

theorem finGen_iff {m : ℕ} (E : Fin m → ℕ × ℕ × ℕ) (g : Fin m → Poly3)
    (hg : ∀ i, g i = mon3 (E i).1 (E i).2.1 (E i).2.2) (x : Poly3) :
    finGenMem PR g x ↔ SP (UE E) x := by
  classical
  constructor
  · rintro ⟨cf, rfl⟩ a b c h
    rw [finSum_apply] at h
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [PR_mul, hg, mul_mon] at hi
    refine ⟨i, ?_⟩
    by_contra hn
    exact hi (if_neg hn)
  · intro hx
    refine ⟨coefSel E x, poly_ext fun a b c => ?_⟩
    rw [finSum_apply]
    have term : ∀ i, PR.mul (coefSel E x i) (g i) a b c =
        if selO E a b c = some i then x a b c else 0 := by
      intro i
      rw [PR_mul, hg, mul_mon]
      by_cases h1 : (E i).1 ≤ a ∧ (E i).2.1 ≤ b ∧ (E i).2.2 ≤ c
      · rw [if_pos h1]
        unfold coefSel
        rw [Nat.sub_add_cancel h1.1, Nat.sub_add_cancel h1.2.1, Nat.sub_add_cancel h1.2.2]
      · rw [if_neg h1]
        have : selO E a b c ≠ some i := by
          intro hs
          unfold selO at hs
          split_ifs at hs with hu
          injection hs with hs'
          exact h1 (hs' ▸ Classical.choose_spec hu)
        rw [if_neg this]
    simp only [term]
    cases hs : selO E a b c with
    | none =>
      simp only [reduceCtorEq, if_false, Finset.sum_const_zero]
      by_contra hx0
      have := hx a b c hx0
      unfold selO at hs
      rw [dif_pos this] at hs
      cases hs
    | some i0 =>
      simp

def shiftP (v : Poly3) (e1 e2 e3 : ℕ) : Poly3 := fun a b c => v (a+e1) (b+e2) (c+e3)

theorem shiftP_apply (v : Poly3) (e1 e2 e3 a b c : ℕ) :
    shiftP v e1 e2 e3 a b c = v (a+e1) (b+e2) (c+e3) := rfl

theorem form1_iff (e1 e2 e3 : ℕ) (v : Poly3) :
    (∃ a, v = PR.mul a (mon3 e1 e2 e3)) ↔ SP (fun a b c => e1 ≤ a ∧ e2 ≤ b ∧ e3 ≤ c) v := by
  constructor
  · rintro ⟨a, rfl⟩ p q r h
    rw [PR_mul, mul_mon] at h
    by_contra hn
    exact h (if_neg hn)
  · intro hv
    refine ⟨shiftP v e1 e2 e3, poly_ext fun a b c => ?_⟩
    rw [PR_mul, mul_mon]
    split_ifs with h
    · rw [shiftP_apply, Nat.sub_add_cancel h.1, Nat.sub_add_cancel h.2.1, Nat.sub_add_cancel h.2.2]
    · by_contra hne
      exact h (hv a b c hne)

def Q2P (a1 b1 c1 a2 b2 c2 : ℕ) (a b c : ℕ) : Prop :=
  (a1 ≤ a ∧ b1 ≤ b ∧ c1 ≤ c) ∨ (a2 ≤ a ∧ b2 ≤ b ∧ c2 ≤ c)

def Q3P (a1 b1 c1 a2 b2 c2 a3 b3 c3 : ℕ) (a b c : ℕ) : Prop :=
  (a1 ≤ a ∧ b1 ≤ b ∧ c1 ≤ c) ∨ (a2 ≤ a ∧ b2 ≤ b ∧ c2 ≤ c) ∨ (a3 ≤ a ∧ b3 ≤ b ∧ c3 ≤ c)

theorem form2_iff (a1 b1 c1 a2 b2 c2 : ℕ) (v : Poly3) :
    (∃ a b, v = PR.add (PR.mul a (mon3 a1 b1 c1)) (PR.mul b (mon3 a2 b2 c2))) ↔
      SP (Q2P a1 b1 c1 a2 b2 c2) v := by
  have conv : (∃ a b, v = PR.add (PR.mul a (mon3 a1 b1 c1)) (PR.mul b (mon3 a2 b2 c2))) ↔
      finGenMem PR ![mon3 a1 b1 c1, mon3 a2 b2 c2] v := by
    constructor
    · rintro ⟨a, b, rfl⟩
      refine ⟨![a, b], poly_ext fun p q r => ?_⟩
      rw [finSum_apply, Fin.sum_univ_two]
      simp
    · rintro ⟨cf, rfl⟩
      refine ⟨cf 0, cf 1, poly_ext fun p q r => ?_⟩
      rw [finSum_apply, Fin.sum_univ_two]
      simp
  rw [conv, finGen_iff ![(a1, b1, c1), (a2, b2, c2)] ![mon3 a1 b1 c1, mon3 a2 b2 c2]
    (by intro i; fin_cases i <;> rfl)]
  apply SP_congr
  intro a b c
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · rintro (h | h)
    exacts [⟨0, h⟩, ⟨1, h⟩]

theorem form3_iff (a1 b1 c1 a2 b2 c2 a3 b3 c3 : ℕ) (v : Poly3) :
    ideal3Mem PR (mon3 a1 b1 c1) (mon3 a2 b2 c2) (mon3 a3 b3 c3) v ↔
      SP (Q3P a1 b1 c1 a2 b2 c2 a3 b3 c3) v := by
  have conv : ideal3Mem PR (mon3 a1 b1 c1) (mon3 a2 b2 c2) (mon3 a3 b3 c3) v ↔
      finGenMem PR ![mon3 a1 b1 c1, mon3 a2 b2 c2, mon3 a3 b3 c3] v := by
    constructor
    · rintro ⟨a, b, c, rfl⟩
      refine ⟨![a, b, c], poly_ext fun p q r => ?_⟩
      rw [finSum_apply, Fin.sum_univ_three]
      simp [add_assoc]
    · rintro ⟨cf, rfl⟩
      refine ⟨cf 0, cf 1, cf 2, poly_ext fun p q r => ?_⟩
      rw [finSum_apply, Fin.sum_univ_three]
      simp [add_assoc]
  rw [conv, finGen_iff ![(a1, b1, c1), (a2, b2, c2), (a3, b3, c3)]
    ![mon3 a1 b1 c1, mon3 a2 b2 c2, mon3 a3 b3 c3] (by intro i; fin_cases i <;> rfl)]
  apply SP_congr
  intro a b c
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  · rintro (h | h | h)
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]

theorem mon_mem (P : ℕ → ℕ → ℕ → Prop) (e1 e2 e3 : ℕ) (he : P e1 e2 e3) :
    SP P (mon3 e1 e2 e3) := by
  intro a b c h
  unfold mon3 at h
  split_ifs at h with hh
  · obtain ⟨rfl, rfl, rfl⟩ := hh
    exact he
  · exact absurd rfl h

theorem shift_SP (P : ℕ → ℕ → ℕ → Prop) (e1 e2 e3 : ℕ)
    (hs : ∀ a b c, P (a+e1) (b+e2) (c+e3) → P a b c) (r : Poly3)
    (h : SP P (PR.mul r (mon3 e1 e2 e3))) : SP P r := by
  intro a b c hne
  apply hs
  apply h
  rw [PR_mul, mul_mon, if_pos ⟨by omega, by omega, by omega⟩]
  simpa using hne

theorem reg_gen (a1 b1 c1 a2 b2 c2 a3 b3 c3 : ℕ)
    (h2 : ∀ a b c, (a1 ≤ a + a2 ∧ b1 ≤ b + b2 ∧ c1 ≤ c + c2) → (a1 ≤ a ∧ b1 ≤ b ∧ c1 ≤ c))
    (h3 : ∀ a b c, Q2P a1 b1 c1 a2 b2 c2 (a + a3) (b + b3) (c + c3) → Q2P a1 b1 c1 a2 b2 c2 a b c)
    (h4 : ¬ Q3P a1 b1 c1 a2 b2 c2 a3 b3 c3 0 0 0) :
    IsRegularSeq3 PR (mon3 a1 b1 c1) (mon3 a2 b2 c2) (mon3 a3 b3 c3) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r h
    apply poly_ext
    intro a b c
    have h' : PR.mul r (mon3 a1 b1 c1) (a + a1) (b + b1) (c + c1) =
        PR.zero (a + a1) (b + b1) (c + c1) := by rw [h]
    rw [PR_mul, mul_mon, if_pos ⟨by omega, by omega, by omega⟩, PR_zero] at h'
    simpa using h'
  · intro r hr
    obtain ⟨a, ha⟩ := hr
    have hs := (form1_iff a1 b1 c1 _).mp ⟨a, ha⟩
    exact (form1_iff a1 b1 c1 r).mpr (shift_SP _ a2 b2 c2 h2 r hs)
  · intro r hr
    have hs := (form2_iff a1 b1 c1 a2 b2 c2 _).mp hr
    exact (form2_iff a1 b1 c1 a2 b2 c2 r).mpr (shift_SP _ a3 b3 c3 h3 r hs)
  · intro h
    have := (form3_iff a1 b1 c1 a2 b2 c2 a3 b3 c3 _).mp h 0 0 0 (by
      show mon3 0 0 0 0 0 0 ≠ 0
      simp [mon3])
    exact h4 this

theorem colon_gen (a1 b1 c1 a2 b2 c2 a3 b3 c3 : ℕ) (PA PB : ℕ → ℕ → ℕ → Prop)
    (hA : UpC PA) (hB : UpC PB)
    (hAB : ∀ a b c a' b' c', PB a b c → PA a' b' c' →
      Q3P a1 b1 c1 a2 b2 c2 a3 b3 c3 (a+a') (b+b') (c+c'))
    (hc : ∀ a b c, ¬ PB a b c → ∃ e1 e2 e3, PA e1 e2 e3 ∧
      ¬ Q3P a1 b1 c1 a2 b2 c2 a3 b3 c3 (a+e1) (b+e2) (c+e3)) :
    ∀ r, (spIdeal PB hB).mem r ↔
      colonMem (ideal3 PR (mon3 a1 b1 c1) (mon3 a2 b2 c2) (mon3 a3 b3 c3)) (spIdeal PA hA) r := by
  intro r
  constructor
  · intro hr j hj
    show ideal3Mem PR (mon3 a1 b1 c1) (mon3 a2 b2 c2) (mon3 a3 b3 c3) (PR.mul r j)
    rw [form3_iff]
    intro a b c hne
    obtain ⟨i, k, l, hi, hk, hl, h1, h2⟩ := mul_ne_zero_supp r j a b c hne
    have := hAB _ _ _ _ _ _ (hr _ _ _ h1) (hj _ _ _ h2)
    rwa [Nat.add_sub_cancel' hi, Nat.add_sub_cancel' hk, Nat.add_sub_cancel' hl] at this
  · intro hr a b c hne
    by_contra hn
    obtain ⟨e1, e2, e3, he, hq⟩ := hc a b c hn
    have hm := hr (mon3 e1 e2 e3) (mon_mem PA e1 e2 e3 he)
    have hm' : ideal3Mem PR (mon3 a1 b1 c1) (mon3 a2 b2 c2) (mon3 a3 b3 c3)
        (PR.mul r (mon3 e1 e2 e3)) := hm
    rw [form3_iff] at hm'
    apply hq
    apply hm'
    rw [PR_mul, mul_mon, if_pos ⟨by omega, by omega, by omega⟩]
    simpa using hne

theorem linked_gen (a1 b1 c1 a2 b2 c2 a3 b3 c3 : ℕ) (PI PJ : ℕ → ℕ → ℕ → Prop)
    (hI : UpC PI) (hJ : UpC PJ)
    (hreg : IsRegularSeq3 PR (mon3 a1 b1 c1) (mon3 a2 b2 c2) (mon3 a3 b3 c3))
    (hQI : ∀ a b c, Q3P a1 b1 c1 a2 b2 c2 a3 b3 c3 a b c → PI a b c)
    (hQJ : ∀ a b c, Q3P a1 b1 c1 a2 b2 c2 a3 b3 c3 a b c → PJ a b c)
    (hJI : ∀ a b c a' b' c', PJ a b c → PI a' b' c' →
      Q3P a1 b1 c1 a2 b2 c2 a3 b3 c3 (a+a') (b+b') (c+c'))
    (hIJ : ∀ a b c a' b' c', PI a b c → PJ a' b' c' →
      Q3P a1 b1 c1 a2 b2 c2 a3 b3 c3 (a+a') (b+b') (c+c'))
    (hJc : ∀ a b c, ¬ PJ a b c → ∃ e1 e2 e3, PI e1 e2 e3 ∧
      ¬ Q3P a1 b1 c1 a2 b2 c2 a3 b3 c3 (a+e1) (b+e2) (c+e3))
    (hIc : ∀ a b c, ¬ PI a b c → ∃ e1 e2 e3, PJ e1 e2 e3 ∧
      ¬ Q3P a1 b1 c1 a2 b2 c2 a3 b3 c3 (a+e1) (b+e2) (c+e3)) :
    DirectlyLinked PR (mon3 a1 b1 c1) (mon3 a2 b2 c2) (mon3 a3 b3 c3)
      (spIdeal PI hI) (spIdeal PJ hJ) := by
  refine ⟨hreg, ?_, ?_, colon_gen _ _ _ _ _ _ _ _ _ PI PJ hI hJ hJI hJc,
    colon_gen _ _ _ _ _ _ _ _ _ PJ PI hJ hI hIJ hIc⟩
  · intro x hx a b c hne
    exact hQI _ _ _ ((form3_iff _ _ _ _ _ _ _ _ _ x).mp hx a b c hne)
  · intro x hx a b c hne
    exact hQJ _ _ _ ((form3_iff _ _ _ _ _ _ _ _ _ x).mp hx a b c hne)

/-! ## The almost complete intersection `(x, y², yz, z²)` is not 3-generated -/

def PJ (a b c : ℕ) : Prop := 1 ≤ a ∨ 2 ≤ b ∨ (1 ≤ b ∧ 1 ≤ c) ∨ 2 ≤ c

theorem upJ : UpC PJ := by intro a b c a' b' c' h; unfold PJ at *; omega

def EJ : Fin 4 → ℕ × ℕ × ℕ := ![(1, 0, 0), (0, 2, 0), (0, 1, 1), (0, 0, 2)]

theorem UE_J (a b c : ℕ) : UE EJ a b c ↔ PJ a b c := by
  unfold PJ
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i <;> simp [EJ] at hi <;> omega
  · intro h
    rcases h with h | h | h | h
    · exact ⟨0, by simp [EJ] <;> omega⟩
    · exact ⟨1, by simp [EJ] <;> omega⟩
    · exact ⟨2, by simp [EJ] <;> omega⟩
    · exact ⟨3, by simp [EJ] <;> omega⟩

theorem gen_mem {m : ℕ} (g : Fin m → Poly3) (k : Fin m) : finGenMem PR g (g k) := by
  classical
  refine ⟨fun i => if i = k then PR.one else PR.zero, poly_ext fun a b c => ?_⟩
  rw [finSum_apply, Finset.sum_eq_single k]
  · show g k a b c = PR.mul (if k = k then PR.one else PR.zero) (g k) a b c
    rw [if_pos rfl, PR.one_mul]
  · intro i _ hik
    show PR.mul (if i = k then PR.one else PR.zero) (g i) a b c = 0
    rw [if_neg hik, PR.mul_comm, cr_mul_zero]
    rfl
  · intro h; exact absurd (Finset.mem_univ k) h

theorem no_mat (C : Matrix (Fin 4) (Fin 3) ℤ) (V : Matrix (Fin 3) (Fin 4) ℤ) (h : C * V = 1) :
    False := by
  have h1 := Matrix.rank_mul_le_left C V
  have h2 := Matrix.rank_le_card_width C
  rw [h, Matrix.rank_one] at h1
  simp at h1 h2
  omega

theorem not3gen (J : Ideal PR) (hJ : ∀ x, J.mem x ↔ SP PJ x) :
    ¬ (∃ g : Fin 3 → Poly3, ∀ x, J.mem x ↔ finGenMem PR g x) := by
  rintro ⟨g, hg⟩
  have hgJ : ∀ k, SP PJ (g k) := fun k => (hJ _).mp ((hg _).mpr (gen_mem g k))
  have hc : ∀ l : Fin 4, ∃ cf : Fin 3 → Poly3,
      mon3 (EJ l).1 (EJ l).2.1 (EJ l).2.2 = finSum PR (fun k => PR.mul (cf k) (g k)) :=
    fun l => (hg _).mp ((hJ _).mpr (mon_mem PJ _ _ _ ((UE_J _ _ _).mp ⟨l, le_refl _, le_refl _, le_refl _⟩)))
  choose cf hcf using hc
  have hmin : ∀ (m : Fin 4) (i j k : ℕ), i ≤ (EJ m).1 → j ≤ (EJ m).2.1 → k ≤ (EJ m).2.2 →
      (i ≠ 0 ∨ j ≠ 0 ∨ k ≠ 0) → ¬ PJ ((EJ m).1 - i) ((EJ m).2.1 - j) ((EJ m).2.2 - k) := by
    intro m i j k hi hj hk hne
    unfold PJ
    fin_cases m <;> simp [EJ] at hi hj hk ⊢ <;> omega
  apply no_mat (Matrix.of fun l k => cf l k 0 0 0)
    (Matrix.of fun k m => g k (EJ m).1 (EJ m).2.1 (EJ m).2.2)
  ext l m
  show (∑ k, cf l k 0 0 0 * g k (EJ m).1 (EJ m).2.1 (EJ m).2.2) = (1 : Matrix (Fin 4) (Fin 4) ℤ) l m
  have e : mon3 (EJ l).1 (EJ l).2.1 (EJ l).2.2 (EJ m).1 (EJ m).2.1 (EJ m).2.2 =
      finSum PR (fun k => PR.mul (cf l k) (g k)) (EJ m).1 (EJ m).2.1 (EJ m).2.2 := by rw [← hcf l]
  rw [finSum_apply] at e
  have e2 : ∀ k, PR.mul (cf l k) (g k) (EJ m).1 (EJ m).2.1 (EJ m).2.2 =
      cf l k 0 0 0 * g k (EJ m).1 (EJ m).2.1 (EJ m).2.2 := by
    intro k
    rw [PR_mul]
    apply mul_low
    intro i j k' hi hj hk hne
    by_contra hz
    exact hmin m i j k' hi hj hk hne (hgJ k _ _ _ hz)
  simp only [e2] at e
  rw [← e]
  fin_cases l <;> fin_cases m <;> simp [EJ, mon3]

/-! ## Concrete ideals -/

def PI2 (a b c : ℕ) : Prop := 2 ≤ a ∨ 2 ≤ b ∨ 2 ≤ c ∨ (1 ≤ a ∧ 1 ≤ b) ∨ (1 ≤ a ∧ 1 ≤ c)
def PI3 (a b c : ℕ) : Prop := 1 ≤ a ∨ 3 ≤ b ∨ (2 ≤ b ∧ 1 ≤ c) ∨ (1 ≤ b ∧ 2 ≤ c) ∨ 3 ≤ c

theorem upI2 : UpC PI2 := by intro a b c a' b' c' h; unfold PI2 at *; omega
theorem upI3 : UpC PI3 := by intro a b c a' b' c' h; unfold PI3 at *; omega

def EI2 : Fin 5 → ℕ × ℕ × ℕ := ![(2, 0, 0), (0, 2, 0), (0, 0, 2), (1, 1, 0), (1, 0, 1)]
def EI3 : Fin 5 → ℕ × ℕ × ℕ := ![(1, 0, 0), (0, 3, 0), (0, 2, 1), (0, 1, 2), (0, 0, 3)]

theorem UE_I2 (a b c : ℕ) : UE EI2 a b c ↔ PI2 a b c := by
  unfold PI2
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i <;> simp [EI2] at hi <;> omega
  · intro h
    rcases h with h | h | h | h | h
    · exact ⟨0, by simp [EI2] <;> omega⟩
    · exact ⟨1, by simp [EI2] <;> omega⟩
    · exact ⟨2, by simp [EI2] <;> omega⟩
    · exact ⟨3, by simp [EI2] <;> omega⟩
    · exact ⟨4, by simp [EI2] <;> omega⟩

theorem UE_I3 (a b c : ℕ) : UE EI3 a b c ↔ PI3 a b c := by
  unfold PI3
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i <;> simp [EI3] at hi <;> omega
  · intro h
    rcases h with h | h | h | h | h
    · exact ⟨0, by simp [EI3] <;> omega⟩
    · exact ⟨1, by simp [EI3] <;> omega⟩
    · exact ⟨2, by simp [EI3] <;> omega⟩
    · exact ⟨3, by simp [EI3] <;> omega⟩
    · exact ⟨4, by simp [EI3] <;> omega⟩

theorem linked2 : DirectlyLinked PR (mon3 2 0 0) (mon3 0 2 0) (mon3 0 0 2)
    (spIdeal PI2 upI2) (spIdeal PJ upJ) := by
  refine linked_gen 2 0 0 0 2 0 0 0 2 PI2 PJ upI2 upJ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · apply reg_gen
    · intro a b c h; omega
    · intro a b c h; unfold Q2P at *; omega
    · unfold Q3P; omega
  · intro a b c h; unfold Q3P PI2 at *; omega
  · intro a b c h; unfold Q3P PJ at *; omega
  · intro a b c a' b' c' h1 h2; unfold Q3P PI2 PJ at *; omega
  · intro a b c a' b' c' h1 h2; unfold Q3P PI2 PJ at *; omega
  · intro a b c h
    unfold PJ at h
    by_cases hc : c = 0
    · exact ⟨1, 0, 1, by unfold PI2; omega, by unfold Q3P; omega⟩
    · exact ⟨1, 1, 0, by unfold PI2; omega, by unfold Q3P; omega⟩
  · intro a b c h
    unfold PI2 at h
    by_cases ha : a = 0
    · exact ⟨1, 0, 0, by unfold PJ; omega, by unfold Q3P; omega⟩
    · exact ⟨0, 1, 1, by unfold PJ; omega, by unfold Q3P; omega⟩

theorem linked3 : DirectlyLinked PR (mon3 1 0 0) (mon3 0 3 0) (mon3 0 0 3)
    (spIdeal PI3 upI3) (spIdeal PJ upJ) := by
  refine linked_gen 1 0 0 0 3 0 0 0 3 PI3 PJ upI3 upJ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · apply reg_gen
    · intro a b c h; omega
    · intro a b c h; unfold Q2P at *; omega
    · unfold Q3P; omega
  · intro a b c h; unfold Q3P PI3 at *; omega
  · intro a b c h; unfold Q3P PJ at *; omega
  · intro a b c a' b' c' h1 h2; unfold Q3P PI3 PJ at *; omega
  · intro a b c a' b' c' h1 h2; unfold Q3P PI3 PJ at *; omega
  · intro a b c h
    unfold PJ at h
    by_cases hb : b = 0
    · exact ⟨0, 2, 1, by unfold PI3; omega, by unfold Q3P; omega⟩
    · exact ⟨0, 1, 2, by unfold PI3; omega, by unfold Q3P; omega⟩
  · intro a b c h
    unfold PI3 at h
    by_cases hb : b = 0
    · exact ⟨0, 2, 0, by unfold PJ; omega, by unfold Q3P; omega⟩
    · by_cases hc : c = 0
      · exact ⟨0, 0, 2, by unfold PJ; omega, by unfold Q3P; omega⟩
      · exact ⟨0, 1, 1, by unfold PJ; omega, by unfold Q3P; omega⟩

def F3 : FreeComplex3 PR 5 7 3 where
  d1 := fun i => mon3 (EI3 i).1 (EI3 i).2.1 (EI3 i).2.2
  d2 := fun _ _ => PR.zero
  d3 := fun _ _ => PR.zero
  d1_d2 := fun _ => finSum_zero PR _ (fun _ => cr_mul_zero PR _)
  d2_d3 := fun _ _ => finSum_zero PR _ (fun _ => cr_mul_zero PR _)

end OMA.P_mo_228409

open OMA.P_mo_228409

theorem OMA.solution : type_of% @OMA.S_mo_228409.main := by
  refine ⟨part1, part2a, part2b, ?_, ?_⟩
  · refine ⟨PR, spIdeal PI2 upI2, spIdeal PJ upJ, rfl, rfl, linked2, ?_, ?_,
      not3gen _ (fun _ => Iff.rfl)⟩
    · intro x
      refine (Iff.trans (finGen_iff EI2 _ ?_ x) (SP_congr UE_I2 x)).symm
      intro i; fin_cases i <;> rfl
    · intro x
      refine (Iff.trans (finGen_iff EJ _ ?_ x) (SP_congr UE_J x)).symm
      intro i; fin_cases i <;> rfl
  · refine ⟨PR, spIdeal PI3 upI3, spIdeal PJ upJ, F3, rfl, rfl, ?_, linked3, ?_,
      not3gen _ (fun _ => Iff.rfl)⟩
    · intro x
      exact (Iff.trans (finGen_iff EI3 F3.d1 (fun _ => rfl) x) (SP_congr UE_I3 x)).symm
    · intro x
      refine (Iff.trans (finGen_iff EJ _ ?_ x) (SP_congr UE_J x)).symm
      intro i; fin_cases i <;> rfl
