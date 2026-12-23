import OMAReductions.R_oeis_a288663_R1
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.GeomSum

open OMA.S_oeis_a288663

namespace OMA.A288663

def tag (k d s : Int) : Option Bool :=
  if s < 0 then some (decide (s % 2 = 1))
  else if d = 0 then some (decide (s % 2 = 0 ∧ (0 < s ∨ k = 0)))
  else if d = 1 then some true
  else if d = 2 then some (if k % 2 = 1 ∧ 0 < s then decide (s % 2 = 0) else decide (s % 2 = 1))
  else if d = 3 then some (decide (k % 2 = 1 ∨ 0 < s))
  else none

def fits (o : Option Bool) (b : Bool) : Prop := o = none ∨ o = some b

instance (o : Option Bool) (b : Bool) : Decidable (fits o b) := by unfold fits; infer_instance

def upd (c e w n s : Bool) : Bool :=
  (493 : Nat).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))

def east (k d s : Int) := if d = 0 then tag k 1 (s-2) else tag (k+1) (d-1) s
def west (k d s : Int) := if k = 0 then east k d s else tag (k-1) (d+1) s
def south (k d s : Int) := if d = 0 then west k d s else tag k (d-1) (s+2)

def legal (k d s : Int) : Prop := ∀ c e w n a : Bool,
  fits (tag k d s) c → fits (east k d s) e → fits (west k d s) w →
  fits (tag k (d+1) (s-2)) n → fits (south k d s) a → fits (tag k d (s+1)) (upd c e w n a)

def allB (P : Bool → Prop) (i : ∀ b, Decidable (P b)) : Decidable (∀ v, P v) := by
  letI := i false; letI := i true
  exact decidable_of_iff _ Bool.forall_bool.symm

instance (k d s : Int) : Decidable (legal k d s) := by
  unfold legal
  apply @allB; intro c; apply @allB; intro e; apply @allB; intro w
  apply @allB; intro n; apply @allB; intro a; infer_instance

def kc (k : Int) := if k < 2 then k else 2 + k % 2
def dc (d : Int) := min d 5
def sc (s : Int) := if 5 < s then 4 + s % 2 else if s < -5 then -4 - s % 2 else s

theorem sT (k d s i j w : Int) (hi : -1 ≤ i ∧ i ≤ 1 := by decide)
    (hj : -1 ≤ j ∧ j ≤ 1 := by decide) (hw : -2 ≤ w ∧ w ≤ 2 := by decide) :
    tag (k+i) (d+j) (s+w) = tag (kc k+i) (dc d+j) (sc s+w) := by
  have hk0 : (k+i = 0) ↔ (kc k+i = 0) := by unfold kc; split <;> omega
  have hkp : (k+i)%2 = (kc k+i)%2 := by unfold kc; split <;> omega
  have hd (v : Int) (hv : 0 ≤ v ∧ v ≤ 3) : (d+j=v) ↔ (dc d+j=v) := by
    unfold dc; rw [Int.min_def]; split <;> omega
  have hsp : (s+w)%2 = (sc s+w)%2 := by unfold sc; split <;> (try split) <;> omega
  have hsneg : (s+w<0) ↔ (sc s+w<0) := by unfold sc; split <;> (try split) <;> omega
  have hspos : (0<s+w) ↔ (0<sc s+w) := by unfold sc; split <;> (try split) <;> omega
  unfold tag
  simp only [hk0,hkp,hd 0 (by decide),hd 1 (by decide),hd 2 (by decide),hd 3 (by decide),hsp,hsneg,hspos]

theorem lc : ∀ k : Fin 4, ∀ d : Fin 6, ∀ a : Fin 11,
  ¬ (k.val = 0 ∧ d.val = 0 ∧ a.val = 4) →
  legal (k.val : Int) (d.val : Int) ((a.val : Int) - 5) := by
  decide +kernel

theorem lA (k d s : Int) (hk : 0 ≤ k) (hd : 0 ≤ d)
    (ht : 0 ≤ 2*(k+d)+s) : legal k d s := by
  have k0 : (k=0) ↔ (kc k=0) := by unfold kc; split <;> omega
  have d0 : (d=0) ↔ (dc d=0) := by unfold dc; rw [Int.min_def]; split <;> omega
  have t0 := sT k d s 0 0 0
  have ta := sT k d s 0 0 1
  have tn := sT k d s 0 1 (-2)
  have te := sT k d s 1 (-1) 0
  have tw := sT k d s (-1) 1 0
  have ts := sT k d s 0 (-1) 2
  simp only [Int.add_zero, Int.add_neg_one] at t0 ta tn te tw ts
  have tminus (b : Int) : b + (-2) = b-2 := by omega
  simp only [tminus] at tn
  have de : east k d s = east (kc k) (dc d) (sc s) := by
    unfold east
    by_cases z : d = 0
    · have zz := d0.mp z
      simp only [if_pos z, if_pos zz]
      simpa only [z, show dc 0 = 0 by decide, Int.zero_add] using tn
    · have zz : dc d ≠ 0 := fun h => z (d0.mpr h)
      simp only [if_neg z, if_neg zz, te]
  have dw : west k d s = west (kc k) (dc d) (sc s) := by
    unfold west
    simp only [k0,de,tw]
  have ds : south k d s = south (kc k) (dc d) (sc s) := by
    unfold south
    simp only [d0,dw,ts]
  unfold legal
  rw [t0,ta,de,dw,ds,tn]
  have kb : 0 ≤ kc k ∧ kc k < 4 := by unfold kc; split <;> omega
  have db : 0 ≤ dc d ∧ dc d < 6 := by unfold dc; rw [Int.min_def]; split <;> omega
  have sb : 0 ≤ sc s+5 ∧ sc s+5 < 11 := by unfold sc; split <;> (try split) <;> omega
  have check := lc ⟨(kc k).toNat, by omega⟩ ⟨(dc d).toNat, by omega⟩ ⟨(sc s+5).toNat, by omega⟩ (by
    dsimp only
    intro h
    have : k=0 := by rw [k0]; omega
    have : d=0 := by rw [d0]; omega
    unfold sc at h; split at h <;> (try split at h) <;> omega)
  dsimp only at check
  rw [show ((kc k).toNat : Int) = kc k by omega, show ((dc d).toNat : Int) = dc d by omega,
    show ((sc s+5).toNat : Int) - 5 = sc s by omega] at check
  exact check

theorem fC (t : Nat) (x y : Int) : cell 493 t (-x) y = cell 493 t x y := by
  induction t generalizing x y with
  | zero => simp only [cell]; congr 1; apply propext; omega
  | succ t ih =>
    simp only [cell, show -x+1 = -(x-1) by omega, show -x-1 = -(x+1) by omega, ih]
    congr 1 <;> omega

theorem sC (t : Nat) (x y : Int) : cell 493 t y x = cell 493 t x y := by
  induction t generalizing x y with
  | zero => simp [cell, and_comm]
  | succ t ih =>
    simp only [cell]
    rw [ih x y, ih x (y+1), ih x (y-1), ih (x+1) y, ih (x-1) y]
    congr 1 <;> omega

theorem se (t : Nat) (k d : Int) (hk : 0 ≤ k) (hd : 0 ≤ d) :
    fits (tag k d ((t:Int)-2*(k+d))) (cell 493 t k (k+d)) := by
  induction t generalizing k d with
  | zero =>
    by_cases z : k+d=0
    · have k0 : k=0 := by omega
      have d0 : d=0 := by omega
      subst k; subst d
      decide
    · have neg : (0:Int)-2*(k+d)<0 := by omega
      change fits (tag k d ((0:Int)-2*(k+d))) (cell 493 0 k (k+d))
      unfold fits tag
      rw [if_pos neg]
      simp [cell,z]
  | succ t ih =>
    let s : Int := (t:Int)-2*(k+d)
    let X : Int → Int → Bool := cell 493 t
    have c : fits (tag k d s) (X k (k+d)) := ih k d hk hd
    have e : fits (east k d s) (X (k+1) (k+d)) := by
      unfold east
      by_cases dz : d=0
      · subst d
        have he := ih k 1 hk (by decide)
        change fits (tag k 1 (s-2)) (cell 493 t (k+1) (k+0))
        rw [Int.add_zero, sC t k (k+1)]
        rwa [show s-2 = (t:Int)-2*(k+1) by dsimp [s]; omega]
      · rw [if_neg dz]
        have he := ih (k+1) (d-1) (by omega) (by omega)
        rwa [show (k+1)+(d-1) = k+d by omega] at he
    have w : fits (west k d s) (X (k-1) (k+d)) := by
      unfold west
      by_cases kz : k=0
      · rw [if_pos kz]
        subst k
        have r := fC t 1 ((0:Int)+d)
        change fits (east 0 d s) (cell 493 t (0-1) (0+d))
        exact r.symm ▸ e
      · rw [if_neg kz]
        have hw := ih (k-1) (d+1) (by omega) (by omega)
        rwa [show (k-1)+(d+1) = k+d by omega] at hw
    have n : fits (tag k (d+1) (s-2)) (X k ((k+d)+1)) := by
      have hn := ih k (d+1) hk (by omega)
      rw [show k+(d+1)=(k+d)+1 by omega, show (t:Int)-2*((k+d)+1)=s-2 by dsimp [s]; omega] at hn
      exact hn
    have a : fits (south k d s) (X k ((k+d)-1)) := by
      unfold south
      by_cases dz : d=0
      · rw [if_pos dz]
        subst d
        simp only [Int.add_zero] at w ⊢
        change fits (west k 0 s) (cell 493 t k (k-1))
        rw [sC t (k-1) k]
        exact w
      · rw [if_neg dz]
        have ha := ih k (d-1) hk (by omega)
        rw [show k+(d-1)=(k+d)-1 by omega, show (t:Int)-2*((k+d)-1)=s+2 by dsimp [s]; omega] at ha
        exact ha
    have h := lA k d s hk hd (by dsimp [s]; omega) _ _ _ _ _ c e w n a
    change fits (tag k d (((t+1:Nat):Int)-2*(k+d))) (upd _ _ _ _ _)
    rw [show (((t+1:Nat):Int)-2*(k+d))=s+1 by dsimp [s]; omega]
    exact h

theorem dg (t j : Nat) : cell 493 t (j : Int) (j : Int) = true ↔
    ((t < 2*j ∧ t % 2 = 1) ∨ (2*j ≤ t ∧ t % 2 = 0 ∧ (2*j < t ∨ j = 0))) := by
  have h := se t (j:Int) 0 (by omega) (by omega)
  simp only [Int.add_zero] at h
  unfold fits tag at h
  by_cases ht : (t:Int)-2*(j:Int)<0
  · simp only [if_pos ht, Option.some.injEq, Option.some_ne_none, false_or] at h
    rw [←h]
    simp only [decide_eq_true_eq]
    omega
  · simp only [if_neg ht, if_true, Option.some.injEq, Option.some_ne_none, false_or] at h
    rw [←h]
    simp only [decide_eq_true_eq]
    omega

lemma aD (t : ℕ) :
    a t = ∑ j ∈ Finset.range (t + 1),
      if cell 493 t (j : ℤ) (j : ℤ) then (2 : ℤ) ^ j else 0 := by
  unfold a
  rw [← Finset.sum_range_reflect (fun j : ℕ =>
    if cell 493 t (j : ℤ) (j : ℤ) then (2 : ℤ) ^ j else 0)]
  apply Finset.sum_congr rfl
  intro j hj
  have hle : j ≤ t := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  simp only [Nat.add_sub_cancel, Nat.cast_sub hle]

lemma tS (n : ℕ) : (∑ i ∈ Finset.range n, (2 : ℤ) ^ i) = 2 ^ n - 1 := by
  simpa using geom_sum_mul (2 : ℤ) n

lemma pS (N m : ℕ) (h : m ≤ N) :
    (∑ i ∈ Finset.range N, if i < m then (2 : ℤ) ^ i else 0) = 2 ^ m - 1 := by
  have hf : (Finset.range N).filter (fun i => i < m) = Finset.range m := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [← Finset.sum_filter, hf, tS]

lemma qS (N m : ℕ) (h : m ≤ N) :
    (∑ i ∈ Finset.range N, if m ≤ i then (2 : ℤ) ^ i else 0) = 2 ^ N - 2 ^ m := by
  have hs : ∀ i : ℕ, (if m ≤ i then (2 : ℤ) ^ i else 0) =
      2 ^ i - (if i < m then 2 ^ i else 0) := by
    intro i
    by_cases hi : i < m
    · simp [hi, Nat.not_le_of_lt hi]
    · simp [hi, Nat.le_of_not_gt hi]
  simp only [hs, Finset.sum_sub_distrib, tS, pS N m h]
  ring

end OMA.A288663

open OMA.A288663 in
theorem OMA.solution : OMA.R_oeis_a288663_R1.H2 := by
  have he : ∀ m : ℕ, 1 ≤ m → a (2*m) = (2:ℤ)^m - 1 := by
    intro m hm
    rw [aD]
    have hh (i : ℕ) : cell 493 (2*m) (i : ℤ) (i : ℤ) = true ↔ i < m := (dg _ _).trans (by omega)
    simp only [hh]
    exact pS _ _ (by omega)
  have ho : ∀ m : ℕ, a (2*m+1) = (4:ℤ)^(m+1) - (2:ℤ)^(m+1) := by
    intro m
    rw [aD]
    have hh (i : ℕ) : cell 493 (2*m+1) (i : ℤ) (i : ℤ) = true ↔ m + 1 ≤ i :=
      (dg _ _).trans (by omega)
    simp only [hh]
    rw [qS _ _ (by omega), show 2*m+1+1 = 2*(m+1) by omega, pow_mul]
    norm_num
  intro n hn
  by_cases hp : n % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * (k + 4) := ⟨n / 2 - 4, by omega⟩
    rw [show 2 * (k + 4) - 2 = 2 * (k + 3) by omega,
      show 2 * (k + 4) - 4 = 2 * (k + 2) by omega,
      show 2 * (k + 4) - 6 = 2 * (k + 1) by omega,
      he _ (by omega), he _ (by omega), he _ (by omega), he _ (by omega)]
    push_cast
    simp only [pow_add]
    ring
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * (k + 3) + 1 := ⟨n / 2 - 3, by omega⟩
    rw [show 2 * (k + 3) + 1 - 2 = 2 * (k + 2) + 1 by omega,
      show 2 * (k + 3) + 1 - 4 = 2 * (k + 1) + 1 by omega,
      show 2 * (k + 3) + 1 - 6 = 2 * k + 1 by omega, ho, ho, ho, ho]
    push_cast
    simp only [pow_add]
    ring
