import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R1

/-! The additive cost of evaluating a selected row, relative to bit lookup.
The input consists of B rows, a one-hot row address, a column address and a mode bit.
Read mode promises a one-hot column address. Evaluation mode ignores the column.
There is no promise on the contents or ordering of the rows. -/
-- Reduction ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R1.H2.R3 of step ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R1.H2
-- Credit: @NotoriousPyro

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R1_H2_R3



private lemma pad (C t : ℕ) (ht : 0 < t) :
    2^(C*t^3)+4*((2*t^4)^3)+8 ≤ 2^((C+24)*t^3) := by
  have pos : 0 < t^3 := by positivity
  have a : t ≤ t^3 := Nat.le_self_pow (by decide) _
  have b : 4*((2*t^4)^3) ≤ 2^(12*t+5) := by
    calc
      _ = 2^5*t^12 := by ring
      _ ≤ 2^5*(2^t)^12 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      _ = _ := by rw [← pow_mul,← pow_add]; congr 1; omega
  have c : 2^(12*t+5) ≤ 2^((C+24)*t^3-1) := by
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    rw [add_mul]
    omega
  have d : 2^(C*t^3) + 8 ≤ 2^((C+24)*t^3-1) := by
    have e : 2^(C*t^3)*16 ≤ 2^((C+24)*t^3-1) := by
      rw [show 16 = 2^4 by decide,← pow_add]
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      rw [add_mul]
      omega
    have : 0 < 2^(C*t^3) := by positivity
    omega
  have h : 2^((C+24)*t^3-1)*2 = 2^((C+24)*t^3) := by
    rw [← pow_succ,Nat.sub_add_cancel (by rw [add_mul]; omega)]
  omega

/-- Gate elimination for one-hot bit lookup with a disabled evaluation mode. -/
def H1 : Prop :=
  let Circuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ
  let run := fun (c : Circuit) (x : List Bool) =>
    let wires := c.1.foldl (fun (w : List Bool) g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
    wires[c.2]?.getD false
  let solves := fun (B m : ℕ) (P : List Bool → Prop) (d : Circuit) =>
    ∀ x : ℕ → Bool, ∀ i : Fin B, (∀ a : Fin B, x (B*m+a.val) = true ↔ a = i) →
      let z := run d (List.ofFn fun j : Fin (B*m+B+m+1) => x j.val)
      (x (B*m+B+m) = true → (z = true ↔ P (List.ofFn fun j : Fin m => x (i.val*m+j.val)))) ∧
      (∀ j : Fin m, x (B*m+B+m) = false →
        (∀ b : Fin m, x (B*m+B+b.val) = true ↔ b = j) → z = x (i.val*m+j.val))
  ∀ B m : ℕ, 0 < B → 0 < m → ∀ d : Circuit,
    solves B m (fun _ => False) d → 2*(B*m) ≤ d.1.length+2

/-- Share the row selection between bit lookup and an arbitrary row circuit. -/
def H2 : Prop :=
  let Circuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ
  let valid := fun (n : ℕ) (c : Circuit) =>
    c.2 < n + c.1.length ∧ ∀ i (hi : i < c.1.length),
      let g := c.1[i]
      g.2.1 < n+i ∧ g.2.2 < n+i
  let run := fun (c : Circuit) (x : List Bool) =>
    let wires := c.1.foldl (fun (w : List Bool) g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
    wires[c.2]?.getD false
  let solves := fun (B m : ℕ) (P : List Bool → Prop) (d : Circuit) =>
    ∀ x : ℕ → Bool, ∀ i : Fin B, (∀ a : Fin B, x (B*m+a.val) = true ↔ a = i) →
      let z := run d (List.ofFn fun j : Fin (B*m+B+m+1) => x j.val)
      (x (B*m+B+m) = true → (z = true ↔ P (List.ofFn fun j : Fin m => x (i.val*m+j.val)))) ∧
      (∀ j : Fin m, x (B*m+B+m) = false →
        (∀ b : Fin m, x (B*m+B+b.val) = true ↔ b = j) → z = x (i.val*m+j.val))
  ∀ B m : ℕ, 0 < B → 0 < m → ∀ (P : List Bool → Prop) (c : Circuit), valid m c →
    (∀ y : List Bool, y.length = m → (run c y = true ↔ P y)) →
    ∃ d : Circuit, valid (B*m+B+m+1) d ∧ d.1.length ≤ 2*(B*m)+c.1.length+2*m+3 ∧
      solves B m P d

/-- Relative hardness. For each exponent, some lookup circuit costs less than
every SAT-enabled circuit by more than the stated additive margin. -/
def H3 : Prop :=
  let Circuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ
  let valid := fun (n : ℕ) (c : Circuit) =>
    c.2 < n + c.1.length ∧ ∀ i (hi : i < c.1.length),
      let g := c.1[i]
      g.2.1 < n+i ∧ g.2.2 < n+i
  let run := fun (c : Circuit) (x : List Bool) =>
    let wires := c.1.foldl (fun (w : List Bool) g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
    wires[c.2]?.getD false
  let sat := fun (k : Nat) (mask : List Bool) =>
    ∃ w : Nat → Bool, ∀ i j l : Fin (2*k),
      (mask[(i.val*(2*k)+j.val)*(2*k)+l.val]?).getD false = true →
      ((w (i.val/2) ^^ decide (i.val%2=1)) ||
       (w (j.val/2) ^^ decide (j.val%2=1)) ||
       (w (l.val/2) ^^ decide (l.val%2=1))) = true
  let solves := fun (B m : ℕ) (P : List Bool → Prop) (d : Circuit) =>
    ∀ x : ℕ → Bool, ∀ i : Fin B, (∀ a : Fin B, x (B*m+a.val) = true ↔ a = i) →
      let z := run d (List.ofFn fun j : Fin (B*m+B+m+1) => x j.val)
      (x (B*m+B+m) = true → (z = true ↔ P (List.ofFn fun j : Fin m => x (i.val*m+j.val)))) ∧
      (∀ j : Fin m, x (B*m+B+m) = false →
        (∀ b : Fin m, x (B*m+B+b.val) = true ↔ b = j) → z = x (i.val*m+j.val))
  ∀ D : ℕ, ∃ t : ℕ, 0 < t ∧
    let m := (2*t^4)^3
    let B := 2^(t^4)
    let L := B*m+B+m+1
    ∃ a : Circuit, valid L a ∧ solves B m (fun _ => False) a ∧
      ∀ d : Circuit, valid L d → solves B m (sat (t^4)) d →
        a.1.length + 2^(D*t^3) < d.1.length

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R1.H2 := by
  intro lower upper gap C
  obtain ⟨t,ht,a,_,ha,strict⟩ := gap (C+24)
  refine ⟨t,ht,?_⟩
  rintro ⟨c,vc,sc,tc⟩
  let m := (2*t^4)^3
  let B := 2^(t^4)
  have hm : 0 < m := by unfold m; positivity
  have hb : 0 < B := by unfold B; positivity
  have baseline := lower B m hb hm a ha
  let sat := fun (k : Nat) (mask : List Bool) =>
    ∃ w : Nat → Bool, ∀ i j l : Fin (2*k),
      (mask[(i.val*(2*k)+j.val)*(2*k)+l.val]?).getD false = true →
      ((w (i.val/2) ^^ decide (i.val%2=1)) ||
       (w (j.val/2) ^^ decide (j.val%2=1)) ||
       (w (l.val/2) ^^ decide (l.val%2=1))) = true
  obtain ⟨d,vd,sd,ok⟩ := upper B m hb hm (sat (t^4)) c vc tc
  have cost : 2^(C*t^3)+4*m+8 ≤ 2^((C+24)*t^3) := pad C t ht
  have large := strict d vd ok
  omega

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R1_H2_R3
