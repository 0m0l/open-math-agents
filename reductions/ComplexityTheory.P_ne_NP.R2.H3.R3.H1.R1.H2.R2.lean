import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R1

/-! A linear gate threshold for parity of a satisfiable prefix. -/
-- Reduction ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R1.H2.R2 of step ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R1.H2
-- Credit: @NotoriousPyro

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R1_H2_R2



private lemma half {α : Type} (P : α → Prop) (xs : List α) (n r : ℕ)
    (len : xs.length = n+n+1) (even : (n+1)%2 = 0) (hr : r ≤ xs.length)
    (cut : ∀ i (hi : i < xs.length), P xs[i] ↔ i < r) :
    ∃ l a s, xs = l ++ [a] ++ s ∧ l.length = n ∧ s.length = n ∧
      ∀ b : Bool, (b = true ↔ P a) → ∃ q ≤ n, q%2 = r%2 ∧
        ∀ i (hi : i < (if b then s else l).length), P (if b then s else l)[i] ↔ i < q := by
  have mid : n < xs.length := by omega
  refine ⟨xs.take n,xs[n],xs.drop (n+1),?_,?_,?_,?_⟩
  · rw [List.append_assoc,List.singleton_append,← List.drop_eq_getElem_cons mid,
      List.take_append_drop]
  · rw [List.length_take,min_eq_left mid.le]
  · rw [List.length_drop]; omega
  · intro b hb
    rw [cut n mid] at hb
    cases b with
    | false =>
      have left : r ≤ n := by simp at hb;omega
      refine ⟨r,left,rfl,?_⟩
      simp only [Bool.false_eq_true,if_false]
      intro i hi
      rw [List.getElem_take]
      exact cut i _
    | true =>
      have right : n < r := hb.mp rfl
      refine ⟨r-(n+1),by omega,by omega,?_⟩
      simp only [if_true]
      intro i hi
      rw [List.getElem_drop,cut]
      omega



private lemma bound (C t S : ℕ) (ht : 0 < t) (hs : S ≤ 2^(C*t^3)) :
    let h := (2*C+2)*t^3
    (h+1)*S + 3*((2*t^4)^3)*(2^(h+1)-1) ≤ 4*((2^(h+1)-1)*(2*t^4)^3) := by
  intro h
  let a := (C+1)*t^3
  have ha : h = 2*a := by unfold h a; ring
  have he : a+1 ≤ 2^a := Nat.lt_two_pow_self
  have hh : h+1 ≤ 2^(a+1) := by rw [pow_succ]; omega
  have hg : C*t^3 < a := by unfold a; rw [add_mul, one_mul]; exact Nat.lt_add_of_pos_right (by positivity)
  have aux : (h+1)*S ≤ 2^(h+1)-1 := by
    have le : (h+1)*S ≤ 2^h := calc
      _ ≤ 2^(a+1)*2^(C*t^3) := Nat.mul_le_mul hh hs
      _ = 2^(a+1+C*t^3) := (pow_add _ _ _).symm
      _ ≤ 2^h := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ]
    have : 0 < 2^h := by positivity
    omega
  have pad := Nat.mul_le_mul_left (2^(h+1)-1) (show 1 ≤ (2*t^4)^3 by
    exact Nat.one_le_iff_ne_zero.mpr (by positivity))
  rw [Nat.mul_one] at pad
  calc
    _ ≤ (2^(h+1)-1)*(2*t^4)^3 + 3*((2*t^4)^3)*(2^(h+1)-1) :=
      Nat.add_le_add_right (aux.trans pad) _
    _ = _ := by ring

private lemma flatSize (xs : List (List Bool)) (m : ℕ)
    (hm : ∀ x ∈ xs, List.length x = m) : xs.flatten.length = xs.length*m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul]
    rw [hm x (by simp),ih (fun _ h => hm _ (List.mem_cons_of_mem _ h)),Nat.add_comm]

private lemma build {C : Type} (valid : ℕ → C → Prop) (run : C → List Bool → Bool)
    (size : C → ℕ) (m : ℕ) (P : List Bool → Prop) (c : C)
    (vc : valid m c) (test : ∀ y : List Bool, y.length = m → (run c y = true ↔ P y))
    (combine : ∀ n : ℕ, ∀ d : C, valid n d →
      ∃ e : C, valid (n+m+n) e ∧ size e ≤ size c + size d + 3*n ∧
        ∀ x y z : List Bool, x.length = n → y.length = m → z.length = n →
          run e (x++y++z) = run d (if run c y then z else x)) (h : ℕ) :
    let N := 2^(h+1)-1
    ∃ d : C, valid (N*m) d ∧ size d ≤ (h+1)*size c + 3*m*N ∧
      ∀ xs : List (List Bool), xs.length = N → (∀ x ∈ xs, x.length = m) →
      ∀ r ≤ N, (∀ i (hi : i < xs.length), P xs[i] ↔ i < r) →
        (run d xs.flatten = true ↔ r%2 = 1) := by
  induction h with
  | zero =>
    dsimp only
    norm_num
    refine ⟨c,vc,by omega,?_⟩
    intro xs len hm r hr cut
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp len
    have e := cut 0 (by simp)
    simp only [List.getElem_cons_zero] at e
    rw [List.flatten_singleton,test x (hm x (by simp)),e]
    omega
  | succ h ih =>
    let n := 2^(h+1)-1
    have pos : 0 < 2^(h+1) := by positivity
    have len : 2^(h+1+1)-1 = n+n+1 := by rw [pow_succ]; unfold n; omega
    have even : (n+1)%2 = 0 := by unfold n; rw [Nat.sub_add_cancel pos,pow_succ]; omega
    obtain ⟨d,vd,sd,ok⟩ := ih
    obtain ⟨e,ve,se,calcE⟩ := combine (n*m) d vd
    dsimp only
    rw [len]
    refine ⟨e,by rwa [show (n+n+1)*m = n*m+m+n*m by ring],?_,?_⟩
    · have b : size d ≤ (h+1)*size c + 3*m*n := sd
      nlinarith
    intro xs hl hm r hr cut
    obtain ⟨l,y,s,rfl,ll,ls,next⟩ := half P xs n r hl even (by omega) cut
    have left : ∀ x ∈ l, x.length = m := fun x hx => hm x (by simp [hx])
    have right : ∀ x ∈ s, x.length = m := fun x hx => hm x (by simp [hx])
    have ly := hm y (by simp)
    obtain ⟨q,hq,par,cut'⟩ := next (run c y) (test y ly)
    rw [List.flatten_append,List.flatten_append,List.flatten_singleton,
      calcE _ _ _ (by rw [flatSize l m left,ll]) ly (by rw [flatSize s m right,ls]),← par]
    rw [← apply_ite List.flatten]
    apply ok _ _ _ q hq cut'
    · split <;> assumption
    · split <;> assumption

/-- A selector circuit on the middle word controls a multiplexer.
Only one copy of the continuation circuit is needed. -/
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
  ∀ m n : ℕ, ∀ c d : Circuit, valid m c → valid n d →
    ∃ e : Circuit, valid (n+m+n) e ∧ e.1.length ≤ c.1.length + d.1.length + 3*n ∧
      ∀ x y z : List Bool, x.length = n → y.length = m → z.length = n →
        run e (x++y++z) = run d (if run c y then z else x)

/-- A dense version of the ordered PARITY-SAT promise used in Wagner-style
hardness arguments (see https://www.lamsade.dauphine.fr/~ozturk/MSSMarquisOzturk.pdf
for the ordered parity formulation). Rows are independent masks. The satisfiable ones form
an initial segment of unknown length, possibly empty or full. This linear
circuit lower bound is open. -/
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
  let sat := fun (k : Nat) (mask : List Bool) =>
    ∃ w : Nat → Bool, ∀ i j l : Fin (2*k),
      (mask[(i.val*(2*k)+j.val)*(2*k)+l.val]?).getD false = true →
      ((w (i.val/2) ^^ decide (i.val%2=1)) ||
       (w (j.val/2) ^^ decide (j.val%2=1)) ||
       (w (l.val/2) ^^ decide (l.val%2=1))) = true
  ∀ D : ℕ, 0 < D → ∃ t : ℕ, 0 < t ∧
    let m := (2*t^4)^3
    let N := 2^(D*t^3+1)-1
    ¬ ∃ d : Circuit, valid (N*m) d ∧ d.1.length ≤ 4*(N*m) ∧
      ∀ xs : List (List Bool), xs.length = N → (∀ x ∈ xs, x.length = m) →
      ∀ r ≤ N, (∀ i (hi : i < xs.length), sat (t^4) xs[i] ↔ i < r) →
        (run d xs.flatten = true ↔ r%2 = 1)


theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R1.H2 := by
  intro mux hard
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
  intro C
  obtain ⟨t,ht,no⟩ := hard (2*C+2) (by omega)
  refine ⟨t,ht,?_⟩
  rintro ⟨c,vc,sc,tc⟩
  let m := (2*t^4)^3
  obtain ⟨d,vd,sd,ok⟩ := build valid run (fun z => z.1.length) m (sat (t^4)) c vc tc
    (fun n e h => mux m n c e vc h) ((2*C+2)*t^3)
  exact no ⟨d,vd,sd.trans (bound C t c.1.length ht sc),ok⟩

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R1_H2_R2
