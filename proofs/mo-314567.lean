import OMAStatements.S_mo_314567
import Mathlib

-- Problem: mo-314567
-- Upstream: https://mathoverflow.net/questions/314567
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_314567
open OMA.S_mo_314567

def G (q : ℤ) := intSum (fun i => q ^ i)

def F (q : ℤ) (a b c : ℕ) :=
  if c ≤ a+b ∧ (a+b+c)%2 = 0 then G q (min (min a b) ((a+b-c)/2) + 1) else 0

def D (q : ℤ) (a b c : ℕ) :=
  if c ≤ a+b ∧ a ≤ b+c ∧ (a+b+c)%2 = 0 then
    if a+c ≤ b then q^a + (if a = 0 then 0 else q^(a-1))
    else q^((a+b-c)/2)
  else 0

lemma diff (q : ℤ) (a b c : ℕ) :
    F q a b c = D q a b c + (if 2 ≤ a then F q (a-2) b c else 0) := by
  unfold F D
  by_cases h : c ≤ a+b ∧ (a+b+c)%2 = 0
  · rw [if_pos h]
    by_cases ha : a ≤ b+c
    · rw [if_pos (by omega : c ≤ a+b ∧ a ≤ b+c ∧ (a+b+c)%2 = 0)]
      by_cases hb : a+c ≤ b
      · rw [if_pos hb, show min (min a b) ((a+b-c)/2) = a by omega]
        by_cases ht : 2 ≤ a
        · rw [if_pos ht, if_pos (by omega : c ≤ a-2+b ∧ (a-2+b+c)%2 = 0),
            show min (min (a-2) b) ((a-2+b-c)/2) = a-2 by omega,
            if_neg (by omega : a ≠ 0)]
          have e : G q (a+1) = G q (a-2) + q^(a-2) + q^(a-1) + q^a := by
            obtain ⟨d,rfl⟩ : ∃ d, a = d+2 := ⟨a-2, by omega⟩
            rfl
          rw [e, show G q (a-2+1) = G q (a-2) + q^(a-2) from rfl]
          ring
        · rw [if_neg ht]
          interval_cases a <;> simp [G, intSum, add_comm]
      · rw [if_neg hb, show min (min a b) ((a+b-c)/2) = (a+b-c)/2 by omega,
          show G q ((a+b-c)/2+1) = G q ((a+b-c)/2) + q^((a+b-c)/2) from rfl,
          add_comm]
        congr 1
        split_ifs
        · congr 1; omega
        all_goals rw [show (a+b-c)/2 = 0 by omega]; rfl
    · rw [if_neg (by omega : ¬ (c ≤ a+b ∧ a ≤ b+c ∧ (a+b+c)%2 = 0)), zero_add,
        if_pos (by omega : 2 ≤ a), if_pos (by omega : c ≤ a-2+b ∧ (a-2+b+c)%2 = 0)]
      congr 1; omega
  · rw [if_neg h]
    split_ifs <;> omega

lemma stepD (q : ℤ) (a b c : ℕ) :
    D q a b c = heckeStratumMul q a b c + (if 2 ≤ b then D q a (b-2) c else 0) := by
  unfold D heckeStratumMul
  dsimp only
  split_ifs <;> try omega
  all_goals
    try simp only [add_zero]
    try rfl
  all_goals
    try rw [show (a+(b-2)-c)/2 = (a+b-c)/2 - 1 by omega]
    try rw [show (a+b-c)/2 = a by omega]
    try rw [show (a+b-c)/2 = 0 by omega]
    try rw [show a = 0 by omega]
    try rw [show a = 1 by omega]
    try simp only [pow_zero, pow_one, Nat.sub_self]
    try ring1
  all_goals
    have power (n : ℕ) (hn : 0 < n) : q^n = q^(n-1)*q := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    rw [power _ (by omega)]
    ring

lemma shiftSum (f : ℕ → ℤ) (n : ℕ) :
    intSum f (n+1) = f 0 + intSum (fun i => f (i+1)) n := by
  induction n with
  | zero => simp [intSum]
  | succ n ih => rw [intSum, ih, intSum, add_assoc]

lemma telescope (f g : ℕ → ℤ)
    (h : ∀ a, g a = f a + (if 2 ≤ a then g (a-2) else 0)) (a : ℕ) :
    intSum (fun i => f (a-2*i)) (a/2+1) = g a := by
  rw [shiftSum, h a]
  simp only [mul_zero, Nat.sub_zero]
  congr 1
  split
  · convert telescope f g h (a-2) using 2
    · funext i
      congr 1
      omega
    · omega
  · rw [show a/2 = 0 by omega]; rfl
termination_by a

lemma trunc (q : ℤ) (a b c n : ℕ) (hn : 2*n ≤ a+b) :
    intSum (fun k => q^k * icTraceCoeff (a+b-2*k) c) (n+1) =
      if c ≤ a+b ∧ (a+b+c)%2 = 0 then G q (min n ((a+b-c)/2)+1) else 0 := by
  induction n with
  | zero => simp [intSum, icTraceCoeff, G]
  | succ n ih =>
    rw [intSum, ih (by omega)]
    unfold icTraceCoeff
    split_ifs <;> try omega
    · rw [show min n ((a+b-c)/2) = n by omega,
          show min (n+1) ((a+b-c)/2) = n+1 by omega, mul_one]
      rfl
    · rw [mul_zero, add_zero]
      congr 1; omega


lemma count (l u : ℤ) (m : ℕ) :
    intSum (fun j => if l ≤ (j : ℤ) ∧ (j : ℤ) ≤ u then 1 else 0) m =
      (min (m : ℤ) (u+1) - max 0 l).toNat := by
  induction m with
  | zero => rw [intSum]; omega
  | succ m ih => rw [intSum, ih]; split <;> omega

lemma eqSum (f g : ℕ → ℤ) (m : ℕ) (h : ∀ i, i < m → f i = g i) :
    intSum f m = intSum g m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [intSum, intSum, ih (by intros; apply h; omega), h m (by omega)]

lemma chars (a b : ℕ) (n : ℤ) :
    satakeCharMul a b n =
      intSum (fun k => satakeChar (a+b-2*k) n) (min a b+1) := by
  unfold satakeCharMul
  by_cases hp : (n+a+b)%2 = 0
  · trans (↑((min ((a+1 : ℕ) : ℤ) ((n+a+b)/2+1) - max 0 ((n+a-b)/2)).toNat) : ℤ)
    · rw [← count]
      apply eqSum
      intro i hi
      unfold satakeChar
      split_ifs <;> omega
    · symm
      trans (↑((min ((min a b+1 : ℕ) : ℤ) (min ((a+b+n)/2) ((a+b-n)/2)+1) - max 0 (0 : ℤ)).toNat) : ℤ)
      · rw [← count]
        apply eqSum
        intro i hi
        unfold satakeChar
        split_ifs <;> omega
      · omega
  · have z (m : ℕ) : intSum (fun _ => 0) m = 0 := by
      induction m with
      | zero => rfl
      | succ m ih => rw [intSum, ih, add_zero]
    trans 0
    · rw [← z (a+1)]
      apply eqSum
      intro i hi
      unfold satakeChar
      split <;> omega
    · symm
      rw [← z (min a b+1)]
      apply eqSum
      intro i hi
      unfold satakeChar
      split <;> omega

lemma extractCoeff (m : ℕ → ℤ) (c N : ℕ) :
    intSum (fun i => m i * satakeChar i c) N -
    intSum (fun i => m i * satakeChar i ((c : ℤ)+2)) N =
    if c < N then m c else 0 := by
  induction N with
  | zero => simp [intSum]
  | succ N ih =>
    rw [intSum, intSum, add_sub_add_comm, ih]
    by_cases h : c = N
    · subst c
      unfold satakeChar
      split_ifs <;> omega
    · have e : satakeChar N c = satakeChar N ((c : ℤ)+2) := by
        unfold satakeChar
        split_ifs <;> omega
      rw [e, sub_self, add_zero]
      split_ifs <;> omega

end OMA.Aux_mo_314567

open OMA.Aux_mo_314567 OMA.S_mo_314567

theorem OMA.solution : type_of% @OMA.S_mo_314567.main := by
  refine ⟨?_, chars, ?_⟩
  · intro q a b c
    rw [trunc q a b c (min a b) (by omega)]
    change icBallConv q a b c = F q a b c
    unfold icBallConv
    rw [← telescope (fun x => D q x b c) (fun x => F q x b c) (fun x => diff q x b c) a]
    apply eqSum
    intro i _
    exact telescope (fun y => heckeStratumMul q (a-2*i) y c)
      (fun y => D q (a-2*i) y c) (fun y => stepD q (a-2*i) y c) b
  · intro N f g h c hc
    have e := extractCoeff f c (N+1)
    rw [h, h, extractCoeff, if_pos (by omega : c < N+1), if_pos (by omega : c < N+1)] at e
    exact e.symm
