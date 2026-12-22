import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R1

-- Reduction ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R1.H2.R1 of step ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R1.H2
-- Credit: @NotoriousPyro

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R1_H2_R1

/- The input to graph colouring is a row-major adjacency matrix. A vertex
uses three variables, so a graph on u^4 vertices fits the SAT instance at
t = 2u. Positive triples require a colour and repeated negative literals
forbid equal colours on an edge. No uniqueness clauses are needed.
The nonuniform lower bound in H3 is a hypothesis. -/

def H1 : Prop :=
  let Circuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ
  let valid := fun (n : ℕ) (c : Circuit) =>
    c.2 < n + c.1.length ∧ ∀ i (hi : i < c.1.length),
      let g := c.1[i]
      g.2.1 < n+i ∧ g.2.2 < n+i
  let run := fun (c : Circuit) (x : List Bool) =>
    let wires := c.1.foldl (fun (w : List Bool) g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
    wires[c.2]?.getD false
  let projection := fun (m n : ℕ) (e : List Bool → List Bool) =>
    (∀ x, x.length = m → (e x).length = n) ∧
    ∀ i : Fin n, ∃ b : Bool ⊕ Fin m, ∀ x : List Bool, x.length = m →
      (e x)[i.val]?.getD false = Sum.elim id (fun j => x[j.val]?.getD false) b
  ∀ m n : ℕ, 0 < m → ∀ e, projection m n e → ∀ c, valid n c →
    ∃ d, valid m d ∧ d.1.length ≤ c.1.length + 2 ∧
      ∀ x : List Bool, x.length = m → run d x = run c (e x)

def H2 : Prop :=
  let sat := fun (k : Nat) (mask : List Bool) =>
    ∃ w : Nat → Bool, ∀ i j l : Fin (2*k),
      (mask[(i.val*(2*k)+j.val)*(2*k)+l.val]?).getD false = true →
      ((w (i.val/2) ^^ decide (i.val%2=1)) ||
       (w (j.val/2) ^^ decide (j.val%2=1)) ||
       (w (l.val/2) ^^ decide (l.val%2=1))) = true
  let colourable := fun (n : ℕ) (x : List Bool) =>
    ∃ col : Fin n → Fin 3, ∀ i j : Fin n,
      x[i.val*n+j.val]?.getD false = true → col i ≠ col j
  let projection := fun (m n : ℕ) (e : List Bool → List Bool) =>
    (∀ x, x.length = m → (e x).length = n) ∧
    ∀ i : Fin n, ∃ b : Bool ⊕ Fin m, ∀ x : List Bool, x.length = m →
      (e x)[i.val]?.getD false = Sum.elim id (fun j => x[j.val]?.getD false) b
  ∀ u : ℕ, 0 < u → ∃ e, projection ((u^4)^2) ((2*(2*u)^4)^3) e ∧
    ∀ x : List Bool, x.length = (u^4)^2 → (sat ((2*u)^4) (e x) ↔ colourable (u^4) x)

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
  let colourable := fun (n : ℕ) (x : List Bool) =>
    ∃ col : Fin n → Fin 3, ∀ i j : Fin n,
      x[i.val*n+j.val]?.getD false = true → col i ≠ col j
  ∀ D : ℕ, ∃ u : ℕ, 0 < u ∧
    ¬ ∃ d, valid ((u^4)^2) d ∧ d.1.length ≤ 2^(D*u^3) ∧
      ∀ x : List Bool, x.length = (u^4)^2 → (run d x = true ↔ colourable (u^4) x)

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R1.H2 := by
  intro project encode hard C
  obtain ⟨u,hu,lower⟩ := hard (8*C+2)
  obtain ⟨e,he,correct⟩ := encode u hu
  refine ⟨2*u, by positivity, ?_⟩
  rintro ⟨c,hc,size,decides⟩
  obtain ⟨d,hd,cost,sim⟩ := project ((u^4)^2) _ (by positivity) e he c hc
  refine lower ⟨d, hd, ?_, ?_⟩
  · have exp : C*(2*u)^3+2 ≤ (8*C+2)*u^3 := by
      have hp : 1 ≤ u^3 := Nat.one_le_iff_ne_zero.mpr (by positivity)
      calc
        _ ≤ C*(2*u)^3+2*u^3 := by omega
        _ = _ := by ring
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) exp)
    rw [pow_add]
    have hp : 0 < 2^(C*(2*u)^3) := by positivity
    omega
  · intro x hx
    rw [sim x hx, decides (e x) (he.1 x hx), correct x hx]

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R1_H2_R1
