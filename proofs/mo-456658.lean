import OMAStatements.S_mo_456658
import Mathlib

/-! Own proof (D104) of MathOverflow 456658 (basic representation of `LU(1)`).
* Part 1: the Sobolev form is sesquilinear with `h(g,f) = conj h(f,g)`, so the exponent of the
  cocycle is imaginary; the cocycle identity is an identity of exponents; the cocycle is not a
  coboundary because it is not symmetric (`c((-1,0,0),(1,1,0)) = -1`, `c((1,1,0),(-1,0,0)) = 1`).
* Part 2: everything is checked on basis vectors `|k, α⟩` (`Finsupp.lhom_ext`,
  `Finsupp.induction_linear`).
* Part 3: commutators on basis vectors; irreducibility: `J₀` isolates one charge, the
  annihilators lower the total degree down to a constant, creators and shifts generate all.
* Part 4: explicit bijection: sorted lists; the charge shift `(A,B) ↦ (A+1 ∪ {0 if 0∉B}, B∖{0}-1)`
  (energy changes by the charge) reduces to charge `0`, where Frobenius coordinates
  (peeling off the first hook) give the partition.  Verified separately in core Lean.
* Part 5: `γ · δ_j` has coefficients `γ(n - j)`. -/

namespace OMA.S_mo_456658.D104

def SD (l : List Nat) : Prop := l.Pairwise (fun a b => a > b)
def PT (l : List Nat) : Prop := l.Pairwise (fun a b => a ≥ b) ∧ ∀ x ∈ l, 0 < x

def incr : Nat → List Nat → List Nat
  | 0, _ => []
  | b + 1, l => (l.headD 0 + 1) :: incr b l.tail

def peel : List Nat → List Nat
  | [] => []
  | y :: r => if 2 ≤ y then (y - 1) :: peel r else peel r

def frob : List Nat → List Nat → List Nat
  | a :: A, b :: B => (a + 1) :: incr b (frob A B)
  | _, _ => []

def unfrob : Nat → List Nat → List Nat × List Nat
  | 0, _ => ([], [])
  | _ + 1, [] => ([], [])
  | n + 1, x :: r => ((x - 1) :: (unfrob n (peel r)).1, r.length :: (unfrob n (peel r)).2)

def en (A B : List Nat) : Nat := A.sum + (B.map (· + 1)).sum

theorem incr_length : ∀ (b : Nat) (l : List Nat), (incr b l).length = b
  | 0, _ => rfl
  | b + 1, l => by simp only [incr, List.length_cons, incr_length b l.tail]

theorem peel_length_le : ∀ r : List Nat, (peel r).length ≤ r.length
  | [] => Nat.le_refl _
  | y :: r => by
    have := peel_length_le r
    simp only [peel]
    split <;> simp only [List.length_cons] <;> omega

theorem peel_sum : ∀ r : List Nat, (∀ x ∈ r, 0 < x) → r.sum = r.length + (peel r).sum
  | [] => fun _ => rfl
  | y :: r => fun h => by
    have ih := peel_sum r (fun x hx => h x (List.mem_cons_of_mem y hx))
    have hy := h y List.mem_cons_self
    simp only [peel]
    split <;> simp only [List.sum_cons, List.length_cons] <;> omega

theorem peel_bound : ∀ (r : List Nat) (M : Nat), (∀ z ∈ r, z ≤ M) → ∀ z ∈ peel r, z + 1 ≤ M
  | [] => fun _ _ _ h => absurd h List.not_mem_nil
  | y :: r => fun M h z hz => by
    have ih := peel_bound r M (fun x hx => h x (List.mem_cons_of_mem y hx))
    have hy := h y List.mem_cons_self
    simp only [peel] at hz
    split at hz
    · rcases List.mem_cons.mp hz with rfl | hz
      · omega
      · exact ih z hz
    · exact ih z hz

theorem peel_nil_of_small : ∀ r : List Nat, (∀ z ∈ r, z < 2) → peel r = []
  | [] => fun _ => rfl
  | y :: r => fun h => by
    have hy := h y List.mem_cons_self
    simp only [peel]
    rw [if_neg (by omega)]
    exact peel_nil_of_small r (fun x hx => h x (List.mem_cons_of_mem y hx))

theorem PT_tail {y : Nat} {r : List Nat} (h : PT (y :: r)) : PT r :=
  ⟨(List.pairwise_cons.mp h.1).2, fun x hx => h.2 x (List.mem_cons_of_mem y hx)⟩

theorem PT_head {y : Nat} {r : List Nat} (h : PT (y :: r)) : ∀ z ∈ r, z ≤ y :=
  fun z hz => (List.pairwise_cons.mp h.1).1 z hz

theorem incr_peel : ∀ r : List Nat, PT r → incr r.length (peel r) = r
  | [] => fun _ => rfl
  | y :: r => fun h => by
    have ih := incr_peel r (PT_tail h)
    have hy := h.2 y List.mem_cons_self
    simp only [peel, List.length_cons]
    split
    · simp only [incr, List.headD_cons, List.tail_cons, ih]
      congr 1; omega
    · have hsm : ∀ z ∈ r, z < 2 := fun z hz => by have := PT_head h z hz; omega
      have hp := peel_nil_of_small r hsm
      rw [hp] at ih ⊢
      simp only [incr, List.headD_nil, List.tail_nil, ih]
      congr 1; omega

theorem peel_incr : ∀ (b : Nat) (l : List Nat), PT l → l.length ≤ b → peel (incr b l) = l
  | 0, l => fun _ h => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; rfl
  | b + 1, [] => fun _ _ => by
    simp only [incr, List.headD_nil, List.tail_nil, peel]
    rw [if_neg (by omega)]
    exact peel_incr b [] ⟨List.Pairwise.nil, fun _ h => absurd h List.not_mem_nil⟩ (Nat.zero_le _)
  | b + 1, x :: l => fun h hl => by
    have hx := h.2 x List.mem_cons_self
    simp only [incr, List.headD_cons, List.tail_cons, peel]
    rw [if_pos (by omega)]
    simp only [List.length_cons] at hl
    rw [peel_incr b l (PT_tail h) (by omega)]
    congr 1

theorem incr_mem : ∀ (b : Nat) (l : List Nat) (z : Nat), z ∈ incr b l → z = 1 ∨ ∃ w ∈ l, z = w + 1
  | 0, _, _, h => absurd h List.not_mem_nil
  | b + 1, l, z, h => by
    simp only [incr] at h
    rcases List.mem_cons.mp h with rfl | h
    · cases l with
      | nil => left; rfl
      | cons x l => right; exact ⟨x, List.mem_cons_self, rfl⟩
    · rcases incr_mem b l.tail z h with h1 | ⟨w, hw, e⟩
      · left; exact h1
      · right; exact ⟨w, List.mem_of_mem_tail hw, e⟩

theorem incr_PT : ∀ (b : Nat) (l : List Nat), PT l → PT (incr b l)
  | 0, _, _ => ⟨List.Pairwise.nil, fun _ h => absurd h List.not_mem_nil⟩
  | b + 1, l, h => by
    have ih := incr_PT b l.tail (by cases l with
      | nil => exact h
      | cons x l => exact PT_tail h)
    simp only [incr]
    refine ⟨List.Pairwise.cons (fun z hz => ?_) ih.1, fun z hz => ?_⟩
    · rcases incr_mem b l.tail z hz with rfl | ⟨w, hw, rfl⟩
      · omega
      · cases l with
        | nil => exact absurd hw List.not_mem_nil
        | cons x l =>
          have := PT_head h w hw
          simp only [List.headD_cons]; omega
    · rcases List.mem_cons.mp hz with rfl | hz
      · omega
      · exact ih.2 z hz

end OMA.S_mo_456658.D104
namespace OMA.S_mo_456658.D104

theorem SD_tail {y : Nat} {r : List Nat} (h : SD (y :: r)) : SD r := (List.pairwise_cons.mp h).2
theorem SD_head {y : Nat} {r : List Nat} (h : SD (y :: r)) : ∀ z ∈ r, z < y :=
  fun z hz => (List.pairwise_cons.mp h).1 z hz

theorem PT_nil : PT [] := ⟨List.Pairwise.nil, fun _ h => absurd h List.not_mem_nil⟩

/-- `frob` produces a partition, bounded by `head + 1`, of length `≤ head(B) + 1` -/
theorem frob_PT : ∀ (A B : List Nat), SD A → SD B → A.length = B.length →
    PT (frob A B) ∧ (∀ z ∈ frob A B, z ≤ A.headD 0 + 1) ∧
    (frob A B = [] ∨ (frob A B).length = B.headD 0 + 1)
  | [], _, _, _, _ => ⟨PT_nil, fun _ h => absurd h List.not_mem_nil, Or.inl rfl⟩
  | _ :: _, [], _, _, h => absurd h (by simp)
  | a :: A, b :: B, hA, hB, hl => by
    have ih := frob_PT A B (SD_tail hA) (SD_tail hB) (by simpa using hl)
    have hbd : ∀ z ∈ frob A B, z ≤ a := by
      intro z hz
      have h1 := ih.2.1 z hz
      cases A with
      | nil => simp [frob] at hz
      | cons a' A =>
        have := SD_head hA a' List.mem_cons_self
        simp only [List.headD_cons] at h1; omega
    have hP := incr_PT b (frob A B) ih.1
    refine ⟨⟨List.Pairwise.cons (fun z hz => ?_) hP.1, fun z hz => ?_⟩, fun z hz => ?_, Or.inr ?_⟩
    · rcases incr_mem b _ z hz with rfl | ⟨w, hw, rfl⟩
      · omega
      · have := hbd w hw; omega
    · rcases List.mem_cons.mp hz with rfl | hz
      · omega
      · exact hP.2 z hz
    · simp only [frob] at hz
      rcases List.mem_cons.mp hz with rfl | hz
      · simp
      · rcases incr_mem b _ z hz with rfl | ⟨w, hw, rfl⟩
        · simp
        · have := hbd w hw; simp only [List.headD_cons]; omega
    · simp only [frob, List.length_cons, incr_length, List.headD_cons]

theorem frob_len_le : ∀ (A B : List Nat) (b : Nat), SD (b :: B) → SD A → A.length = B.length →
    (frob A B).length ≤ b := by
  intro A B b hB hA hl
  rcases (frob_PT A B hA (SD_tail hB) hl).2.2 with h | h
  · rw [h]; exact Nat.zero_le _
  · rw [h]
    cases B with
    | nil => cases A with
      | nil => simp [frob] at h
      | cons _ _ => simp at hl
    | cons b' B => have := SD_head hB b' List.mem_cons_self; simp only [List.headD_cons]; omega

theorem unfrob_frob : ∀ (A B : List Nat), SD A → SD B → A.length = B.length →
    ∀ n, (frob A B).length ≤ n → unfrob n (frob A B) = (A, B)
  | [], [], _, _, _, n, _ => by cases n <;> rfl
  | [], _ :: _, _, _, h, _, _ => absurd h (by simp)
  | _ :: _, [], _, _, h, _, _ => absurd h (by simp)
  | a :: A, b :: B, hA, hB, hl, n, hn => by
    have hl' : A.length = B.length := by simpa using hl
    have hlen := frob_len_le A B b hB (SD_tail hA) hl'
    have hPT := (frob_PT A B (SD_tail hA) (SD_tail hB) hl').1
    simp only [frob, List.length_cons, incr_length] at hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [frob, unfrob, incr_length, Nat.add_sub_cancel]
    rw [peel_incr b (frob A B) hPT hlen,
      unfrob_frob A B (SD_tail hA) (SD_tail hB) hl' m (by omega)]

theorem PT_peel : ∀ r : List Nat, PT r → PT (peel r)
  | [] => fun _ => PT_nil
  | y :: r => fun h => by
    have ih := PT_peel r (PT_tail h)
    simp only [peel]
    split
    · refine ⟨List.Pairwise.cons (fun z hz => ?_) ih.1, fun z hz => ?_⟩
      · have := peel_bound r y (PT_head h) z hz; omega
      · rcases List.mem_cons.mp hz with rfl | hz
        · omega
        · exact ih.2 z hz
    · exact ih

theorem frob_unfrob : ∀ (n : Nat) (l : List Nat), PT l → l.length ≤ n →
    SD (unfrob n l).1 ∧ SD (unfrob n l).2 ∧ (unfrob n l).1.length = (unfrob n l).2.length ∧
    frob (unfrob n l).1 (unfrob n l).2 = l ∧ en (unfrob n l).1 (unfrob n l).2 = l.sum ∧
    (∀ M, (∀ z ∈ l, z ≤ M) → ∀ y ∈ (unfrob n l).1, y + 1 ≤ M) ∧
    (∀ y ∈ (unfrob n l).2, y < l.length)
  | 0, l, _, h => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    refine ⟨List.Pairwise.nil, List.Pairwise.nil, rfl, rfl, rfl, fun _ _ _ h => absurd h List.not_mem_nil,
      fun _ h => absurd h List.not_mem_nil⟩
  | n + 1, [], _, _ =>
    ⟨List.Pairwise.nil, List.Pairwise.nil, rfl, rfl, rfl, fun _ _ _ h => absurd h List.not_mem_nil,
      fun _ h => absurd h List.not_mem_nil⟩
  | n + 1, x :: r, h, hn => by
    have hx := h.2 x List.mem_cons_self
    have hr := PT_tail h
    have hpl := peel_length_le r
    simp only [List.length_cons] at hn
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := frob_unfrob n (peel r) (PT_peel r hr) (by omega)
    simp only [unfrob]
    refine ⟨List.Pairwise.cons (fun y hy => ?_) h1, List.Pairwise.cons (fun y hy => ?_) h2, ?_, ?_, ?_,
      fun M hM y hy => ?_, fun y hy => ?_⟩
    · have := h6 (x - 1) (fun z hz => by
        have := peel_bound r x (PT_head h) z hz; omega) y hy
      omega
    · have := h7 y hy; omega
    · simp only [List.length_cons, h3]
    · simp only [frob, h4]
      rw [show x - 1 + 1 = x by omega, incr_peel r hr]
    · have hs := peel_sum r hr.2
      simp only [en, List.sum_cons, List.map_cons] at h5 ⊢
      omega
    · have hxM := hM x List.mem_cons_self
      rcases List.mem_cons.mp hy with rfl | hy
      · omega
      · have := h6 (x - 1) (fun z hz => by
          have := peel_bound r x (PT_head h) z hz; omega) y hy
        omega
    · simp only [List.length_cons]
      rcases List.mem_cons.mp hy with rfl | hy
      · omega
      · have := h7 y hy; omega

end OMA.S_mo_456658.D104
namespace OMA.S_mo_456658.D104

def sgA (A B : List Nat) : List Nat := A.map (· + 1) ++ (if 0 ∈ B then [] else [0])
def sgB (B : List Nat) : List Nat := (B.filter (· ≠ 0)).map (· - 1)
def sg (x : List Nat × List Nat) : List Nat × List Nat := (sgA x.1 x.2, sgB x.2)
def tu (x : List Nat × List Nat) : List Nat × List Nat := (sgB x.1, sgA x.2 x.1)
def ch (x : List Nat × List Nat) : Int := (x.1.length : Int) - x.2.length

theorem sum_map_succ : ∀ l : List Nat, (l.map (· + 1)).sum = l.sum + l.length
  | [] => rfl
  | a :: l => by simp only [List.map_cons, List.sum_cons, List.length_cons, sum_map_succ l]; omega

theorem sum_filter_ne : ∀ l : List Nat, (l.filter (· ≠ 0)).sum = l.sum
  | [] => rfl
  | a :: l => by
    simp only [List.filter_cons, List.sum_cons]
    split
    · simp only [List.sum_cons, sum_filter_ne l]
    · rename_i h
      have : a = 0 := by simpa using h
      subst this
      rw [Nat.zero_add]; exact sum_filter_ne l

theorem map_pred_succ (l : List Nat) :
    ((l.filter (· ≠ 0)).map (· - 1)).map (· + 1) = l.filter (· ≠ 0) := by
  rw [List.map_map]
  conv => rhs; rw [← List.map_id (l.filter (· ≠ 0))]
  apply List.map_congr_left
  intro a ha
  have := (List.mem_filter.mp ha).2
  simp at this
  show a - 1 + 1 = a
  omega

theorem SD_split : ∀ B : List Nat, SD B → B = B.filter (· ≠ 0) ++ (if 0 ∈ B then [0] else [])
  | [] => fun _ => rfl
  | y :: B => fun h => by
    by_cases hy : y = 0
    · subst hy
      have hB : B = [] := by
        cases B with
        | nil => rfl
        | cons z B => have := SD_head h z List.mem_cons_self; omega
      subst hB; rfl
    · have ih := SD_split B (SD_tail h)
      have e1 : (0 ∈ y :: B) = (0 ∈ B) := by
        apply propext; constructor
        · intro h0; rcases List.mem_cons.mp h0 with h0 | h0
          · exact absurd h0.symm hy
          · exact h0
        · exact List.mem_cons_of_mem y
      rw [List.filter_cons_of_pos (by simpa using hy)]
      simp only [e1, List.cons_append]
      exact congrArg (y :: ·) ih

theorem tu_sg (x : List Nat × List Nat) (hB : SD x.2) : tu (sg x) = x := by
  obtain ⟨A, B⟩ := x
  simp only [tu, sg, sgA, sgB]
  have e1 : ((A.map (· + 1) ++ (if 0 ∈ B then [] else [0])).filter (· ≠ 0)) = A.map (· + 1) := by
    rw [List.filter_append]
    have : (A.map (· + 1)).filter (· ≠ 0) = A.map (· + 1) := by
      apply List.filter_eq_self.mpr
      intro a ha; obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha; simp
    rw [this]
    split <;> simp
  have e2 : (0 ∈ A.map (· + 1) ++ (if 0 ∈ B then [] else [0])) ↔ ¬ 0 ∈ B := by
    constructor
    · intro h h0
      rcases List.mem_append.mp h with h | h
      · obtain ⟨b, _, hb⟩ := List.mem_map.mp h; omega
      · rw [if_pos h0] at h; exact absurd h List.not_mem_nil
    · intro h0; apply List.mem_append_right; rw [if_neg h0]; exact List.mem_singleton_self 0
  rw [e1, List.map_map]
  refine Prod.ext ?_ ?_
  · show List.map ((· - 1) ∘ (· + 1)) A = A
    conv => rhs; rw [← List.map_id A]
    apply List.map_congr_left; intro a _; show a + 1 - 1 = a; omega
  · show (List.map (· + 1) (List.map (· - 1) (List.filter (· ≠ 0) B)) ++
      if 0 ∈ A.map (· + 1) ++ (if 0 ∈ B then [] else [0]) then [] else [0]) = B
    rw [map_pred_succ]
    conv => rhs; rw [SD_split B hB]
    congr 1
    by_cases h0 : 0 ∈ B <;> simp [h0]

theorem sg_tu (x : List Nat × List Nat) (hA : SD x.1) : sg (tu x) = x := by
  have h := tu_sg (x.2, x.1) hA
  simp only [tu, sg] at h ⊢
  exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)

theorem SD_sgA (A B : List Nat) (hA : SD A) : SD (sgA A B) := by
  unfold sgA SD
  rw [List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_map]; exact hA.imp (fun h => by omega)
  · split <;> simp
  · intro a ha b hb
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp ha
    split at hb
    · exact absurd hb List.not_mem_nil
    · rw [List.mem_singleton] at hb; subst hb; omega

theorem SD_sgB (B : List Nat) (hB : SD B) : SD (sgB B) := by
  unfold sgB SD
  rw [List.pairwise_map]
  have hf : (B.filter (· ≠ 0)).Pairwise (fun a b => a > b) := hB.sublist List.filter_sublist
  apply List.Pairwise.imp_of_mem _ hf
  intro a b _ hb hab
  have := (List.mem_filter.mp hb).2
  simp at this
  show a - 1 > b - 1
  omega

theorem SD_sg (x : List Nat × List Nat) (h1 : SD x.1) (h2 : SD x.2) : SD (sg x).1 ∧ SD (sg x).2 :=
  ⟨SD_sgA _ _ h1, SD_sgB _ h2⟩

theorem SD_tu (x : List Nat × List Nat) (h1 : SD x.1) (h2 : SD x.2) : SD (tu x).1 ∧ SD (tu x).2 :=
  ⟨SD_sgB _ h1, SD_sgA _ _ h2⟩

theorem len_sgA (A B : List Nat) : (sgA A B).length = A.length + (if 0 ∈ B then 0 else 1) := by
  unfold sgA; rw [List.length_append, List.length_map]; split <;> rfl

theorem len_sgB (B : List Nat) (hB : SD B) : (sgB B).length + (if 0 ∈ B then 1 else 0) = B.length := by
  have h := congrArg List.length (SD_split B hB)
  unfold sgB; rw [List.length_map]
  rw [List.length_append] at h
  by_cases h0 : 0 ∈ B
  · rw [if_pos h0] at h ⊢; rw [List.length_singleton] at h; omega
  · rw [if_neg h0] at h ⊢; rw [List.length_nil] at h; omega

theorem ch_sg (x : List Nat × List Nat) (h2 : SD x.2) : ch (sg x) = ch x + 1 := by
  have h1 := len_sgA x.1 x.2
  have h3 := len_sgB x.2 h2
  show ((sgA x.1 x.2).length : Int) - (sgB x.2).length = ((x.1.length : Int) - x.2.length) + 1
  by_cases h0 : 0 ∈ x.2
  · rw [if_pos h0] at h1 h3; omega
  · rw [if_neg h0] at h1 h3; omega

theorem en_sg (x : List Nat × List Nat) (h2 : SD x.2) :
    (en (sg x).1 (sg x).2 : Int) = en x.1 x.2 + ch x := by
  obtain ⟨A, B⟩ := x
  have e1 : ((sgB B).map (· + 1)).sum = (B.filter (· ≠ 0)).sum := by unfold sgB; rw [map_pred_succ]
  have e2 : (sgA A B).sum = A.sum + A.length := by
    unfold sgA; rw [List.sum_append, sum_map_succ]; by_cases h0 : 0 ∈ B <;> simp [h0]
  have e3 : (B.filter (· ≠ 0)).sum = B.sum := sum_filter_ne B
  have e4 : (B.map (· + 1)).sum = B.sum + B.length := sum_map_succ B
  unfold en ch sg
  simp only []
  rw [e1, e2, e3, e4]
  omega

end OMA.S_mo_456658.D104
namespace OMA.S_mo_456658.D104

def sgN : Nat → List Nat × List Nat → List Nat × List Nat
  | 0, x => x
  | n + 1, x => sg (sgN n x)

def tuN : Nat → List Nat × List Nat → List Nat × List Nat
  | 0, x => x
  | n + 1, x => tuN n (tu x)

def GoodP (x : List Nat × List Nat) : Prop := SD x.1 ∧ SD x.2

theorem good_sgN : ∀ (n : Nat) (x : List Nat × List Nat), GoodP x → GoodP (sgN n x)
  | 0, _, h => h
  | n + 1, x, h => SD_sg _ (good_sgN n x h).1 (good_sgN n x h).2

theorem good_tuN : ∀ (n : Nat) (x : List Nat × List Nat), GoodP x → GoodP (tuN n x)
  | 0, _, h => h
  | n + 1, x, h => good_tuN n (tu x) (SD_tu x h.1 h.2)

theorem tuN_sgN : ∀ (n : Nat) (x : List Nat × List Nat), GoodP x → tuN n (sgN n x) = x
  | 0, _, _ => rfl
  | n + 1, x, h => by
    show tuN n (tu (sg (sgN n x))) = x
    rw [tu_sg _ (good_sgN n x h).2, tuN_sgN n x h]

theorem sgN_tuN : ∀ (n : Nat) (x : List Nat × List Nat), GoodP x → sgN n (tuN n x) = x
  | 0, _, _ => rfl
  | n + 1, x, h => by
    show sg (sgN n (tuN n (tu x))) = x
    rw [sgN_tuN n (tu x) (SD_tu x h.1 h.2), sg_tu x h.1]

theorem ch_sgN : ∀ (n : Nat) (x : List Nat × List Nat), GoodP x → ch (sgN n x) = ch x + n
  | 0, _, _ => by simp [sgN]
  | n + 1, x, h => by
    show ch (sg (sgN n x)) = _
    rw [ch_sg _ (good_sgN n x h).2, ch_sgN n x h]; omega

theorem en_sgN : ∀ (n : Nat) (x : List Nat × List Nat), GoodP x →
    2 * (en (sgN n x).1 (sgN n x).2 : Int) = 2 * en x.1 x.2 + 2 * n * ch x + n * ((n : Int) - 1)
  | 0, _, _ => by simp [sgN]
  | n + 1, x, h => by
    show 2 * (en (sg (sgN n x)).1 (sg (sgN n x)).2 : Int) = _
    rw [en_sg _ (good_sgN n x h).2]
    have ih := en_sgN n x h
    have hc := ch_sgN n x h
    push_cast
    grind

theorem ch_zero_len (y : List Nat × List Nat) (h : ch y = 0) : y.1.length = y.2.length := by
  unfold ch at h; omega

def toPart (x : List Nat × List Nat) : List Nat :=
  if 0 ≤ ch x then frob (tuN (ch x).toNat x).1 (tuN (ch x).toNat x).2
  else frob (sgN (-ch x).toNat x).1 (sgN (-ch x).toNat x).2

def ofPart (k : Int) (l : List Nat) : List Nat × List Nat :=
  if 0 ≤ k then sgN k.toNat (unfrob l.length l) else tuN (-k).toNat (unfrob l.length l)

/-- facts about a balanced (charge `0`) pair -/
theorem bal (y : List Nat × List Nat) (hy : GoodP y) (h0 : ch y = 0) :
    PT (frob y.1 y.2) ∧ unfrob (frob y.1 y.2).length (frob y.1 y.2) = y ∧
    (frob y.1 y.2).sum = en y.1 y.2 := by
  have hl := ch_zero_len y h0
  have hP := (frob_PT y.1 y.2 hy.1 hy.2 hl).1
  have hu := unfrob_frob y.1 y.2 hy.1 hy.2 hl _ (Nat.le_refl _)
  refine ⟨hP, hu, ?_⟩
  have := (frob_unfrob _ (frob y.1 y.2) hP (Nat.le_refl _)).2.2.2.2.1
  rw [hu] at this
  exact this.symm

theorem toPart_spec (x : List Nat × List Nat) (hx : GoodP x) :
    PT (toPart x) ∧ 2 * ((toPart x).sum : Int) + ch x * (ch x - 1) = 2 * en x.1 x.2 ∧
    ofPart (ch x) (toPart x) = x := by
  unfold toPart ofPart
  by_cases hk : 0 ≤ ch x
  · rw [if_pos hk, if_pos hk]
    have hn : ((ch x).toNat : Int) = ch x := Int.toNat_of_nonneg hk
    have hy := good_tuN (ch x).toNat x hx
    have e := sgN_tuN (ch x).toNat x hx
    have hc := ch_sgN (ch x).toNat _ hy
    rw [e] at hc
    have h0 : ch (tuN (ch x).toNat x) = 0 := by omega
    obtain ⟨hP, hu, hs⟩ := bal _ hy h0
    refine ⟨hP, ?_, ?_⟩
    · have he := en_sgN (ch x).toNat _ hy
      rw [e, h0] at he
      rw [hs]
      rw [hn] at he
      grind
    · rw [hu, e]
  · rw [if_neg hk, if_neg hk]
    have hn : ((-ch x).toNat : Int) = -ch x := Int.toNat_of_nonneg (by omega)
    have hy := good_sgN (-ch x).toNat x hx
    have e := tuN_sgN (-ch x).toNat x hx
    have hc := ch_sgN (-ch x).toNat x hx
    have h0 : ch (sgN (-ch x).toNat x) = 0 := by omega
    obtain ⟨hP, hu, hs⟩ := bal _ hy h0
    refine ⟨hP, ?_, ?_⟩
    · have he := en_sgN (-ch x).toNat x hx
      rw [hs]
      rw [hn] at he
      grind
    · rw [hu, e]

theorem ofPart_spec (k : Int) (l : List Nat) (hl : PT l) :
    GoodP (ofPart k l) ∧ ch (ofPart k l) = k ∧ toPart (ofPart k l) = l ∧
    2 * (en (ofPart k l).1 (ofPart k l).2 : Int) = 2 * l.sum + k * (k - 1) := by
  obtain ⟨h1, h2, h3, h4, h5, -, -⟩ := frob_unfrob l.length l hl (Nat.le_refl _)
  have hy : GoodP (unfrob l.length l) := ⟨h1, h2⟩
  have hy0 : ch (unfrob l.length l) = 0 := by unfold ch; rw [h3]; omega
  unfold ofPart
  by_cases hk : 0 ≤ k
  · rw [if_pos hk]
    have hn : (k.toNat : Int) = k := Int.toNat_of_nonneg hk
    have hz := good_sgN k.toNat _ hy
    have hc := ch_sgN k.toNat _ hy
    rw [hy0, hn] at hc
    refine ⟨hz, by omega, ?_, ?_⟩
    · unfold toPart
      rw [if_pos (by omega), show (ch (sgN k.toNat (unfrob l.length l))).toNat = k.toNat by omega,
        tuN_sgN _ _ hy, h4]
    · have he := en_sgN k.toNat _ hy
      rw [hy0, hn, h5] at he
      grind
  · rw [if_neg hk]
    have hn : ((-k).toNat : Int) = -k := Int.toNat_of_nonneg (by omega)
    have hz := good_tuN (-k).toNat _ hy
    have e := sgN_tuN (-k).toNat _ hy
    have hc := ch_sgN (-k).toNat _ hz
    rw [e, hy0, hn] at hc
    refine ⟨hz, by omega, ?_, ?_⟩
    · unfold toPart
      rw [if_neg (by omega), show (-ch (tuN (-k).toNat (unfrob l.length l))).toNat = (-k).toNat by omega,
        e, h4]
    · have he := en_sgN (-k).toNat _ hz
      rw [e, h5, hn] at he
      have hc' : ch (tuN (-k).toNat (unfrob l.length l)) = k := by omega
      rw [hc'] at he
      grind

end OMA.S_mo_456658.D104
namespace OMA.S_mo_456658.D104

theorem SD_sort (s : Finset ℕ) : SD (s.sort (· ≥ ·)) := by
  have h1 := Finset.pairwise_sort s (· ≥ ·)
  have h2 := Finset.sort_nodup s (· ≥ ·)
  unfold SD
  exact (h1.and h2).imp (fun h => lt_of_le_of_ne h.1 (Ne.symm h.2))

theorem SD_nodup {l : List ℕ} (h : SD l) : l.Nodup := h.imp (fun h => Nat.ne_of_gt h)

theorem sum_sort (s : Finset ℕ) (f : ℕ → ℕ) : ((s.sort (· ≥ ·)).map f).sum = ∑ a ∈ s, f a := by
  rw [((Finset.sort_perm_toList s (· ≥ ·)).map f).sum_eq, Finset.sum_map_toList]

theorem sum_sort_id (s : Finset ℕ) : (s.sort (· ≥ ·)).sum = ∑ a ∈ s, a := by
  have h := sum_sort s (fun a => a)
  rw [List.map_id'] at h
  exact h

theorem sum_sort_succ (s : Finset ℕ) : ((s.sort (· ≥ ·)).map (· + 1)).sum = ∑ b ∈ s, (b + 1) :=
  sum_sort s (· + 1)

theorem tf_id {l : List ℕ} (h : SD l) : ∑ a ∈ l.toFinset, a = l.sum := by
  have e := List.sum_toFinset (fun a : ℕ => a) (SD_nodup h)
  rw [List.map_id'] at e
  exact e

theorem tf_succ {l : List ℕ} (h : SD l) : ∑ b ∈ l.toFinset, (b + 1) = (l.map (· + 1)).sum :=
  List.sum_toFinset (· + 1) (SD_nodup h)

/-- pairs of finite sets ↔ pairs of strictly decreasing lists -/
noncomputable def eqL (k : ℤ) (E : ℕ) :
    {p : Finset ℕ × Finset ℕ //
      (p.1.card : ℤ) - (p.2.card : ℤ) = k ∧ (∑ a ∈ p.1, a) + (∑ b ∈ p.2, (b + 1)) = E} ≃
    {x : List ℕ × List ℕ // GoodP x ∧ ch x = k ∧ en x.1 x.2 = E} where
  toFun p := ⟨(p.1.1.sort (· ≥ ·), p.1.2.sort (· ≥ ·)), ⟨SD_sort _, SD_sort _⟩, by
      unfold ch; simp only [Finset.length_sort]; exact p.2.1, by
      unfold en
      rw [sum_sort_id, sum_sort_succ]; exact p.2.2⟩
  invFun x := ⟨(x.1.1.toFinset, x.1.2.toFinset), by
      rw [List.toFinset_card_of_nodup (SD_nodup x.2.1.1), List.toFinset_card_of_nodup (SD_nodup x.2.1.2)]
      exact x.2.2.1, by
      rw [tf_id x.2.1.1, tf_succ x.2.1.2]
      exact x.2.2.2⟩
  left_inv p := by
    apply Subtype.ext
    show ((p.1.1.sort (· ≥ ·)).toFinset, (p.1.2.sort (· ≥ ·)).toFinset) = p.1
    rw [Finset.sort_toFinset, Finset.sort_toFinset]
  right_inv x := by
    apply Subtype.ext
    show (x.1.1.toFinset.sort (· ≥ ·), x.1.2.toFinset.sort (· ≥ ·)) = x.1
    rw [(List.toFinset_sort (· ≥ ·) (SD_nodup x.2.1.1)).mpr (x.2.1.1.imp (fun h => Nat.le_of_lt h)),
      (List.toFinset_sort (· ≥ ·) (SD_nodup x.2.1.2)).mpr (x.2.1.2.imp (fun h => Nat.le_of_lt h))]

theorem weight_eq (μ : ℕ →₀ ℕ) :
    ((Finsupp.toMultiset μ).map (· + 1)).sum = μ.sum (fun n m => (n + 1) * m) := by
  refine μ.induction ?_ ?_
  · simp
  · intro a n f _ _ ih
    rw [Finsupp.toMultiset_add, Multiset.map_add, Multiset.sum_add, ih, Finsupp.toMultiset_single,
      Multiset.map_nsmul, Multiset.sum_nsmul, Multiset.map_singleton, Multiset.sum_singleton,
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring),
      Finsupp.sum_single_index (by simp)]
    simp only [smul_eq_mul]
    ring

theorem pred_succ_list (l : List ℕ) (h : ∀ x ∈ l, 0 < x) : (l.map (· - 1)).map (· + 1) = l := by
  rw [List.map_map]
  conv => rhs; rw [← List.map_id l]
  apply List.map_congr_left
  intro a ha
  have := h a ha
  show a - 1 + 1 = a
  omega

theorem sort_coe_eq (l : List ℕ) (h : l.Pairwise (· ≥ ·)) :
    Multiset.sort (l : Multiset ℕ) (· ≥ ·) = l := by
  refine List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => by omega) (Multiset.pairwise_sort _ _) h ?_
  exact Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _)

/-- multiplicity functions ↔ partitions as decreasing lists -/
noncomputable def eqR (k : ℤ) (E : ℕ) :
    {μ : ℕ →₀ ℕ // ((μ.sum fun n m => (n + 1) * m : ℕ) : ℤ) + k * (k - 1) / 2 = (E : ℤ)} ≃
    {l : List ℕ // PT l ∧ (l.sum : ℤ) + k * (k - 1) / 2 = (E : ℤ)} where
  toFun μ := ⟨Multiset.sort ((Finsupp.toMultiset μ.1).map (· + 1)) (· ≥ ·),
      ⟨Multiset.pairwise_sort _ _, fun x hx => by
        rw [Multiset.mem_sort, Multiset.mem_map] at hx
        obtain ⟨y, _, rfl⟩ := hx
        omega⟩, by
      rw [← Multiset.sum_coe, Multiset.sort_eq, weight_eq]
      exact μ.2⟩
  invFun l := ⟨Multiset.toFinsupp ((l.1 : Multiset ℕ).map (· - 1)), by
      rw [← weight_eq, Multiset.toFinsupp_toMultiset, Multiset.map_map]
      have : ((l.1 : Multiset ℕ).map ((· + 1) ∘ (· - 1))) = (l.1 : Multiset ℕ) := by
        rw [Multiset.map_coe]
        congr 1
        rw [← List.map_map, pred_succ_list l.1 l.2.1.2]
      rw [this, Multiset.sum_coe]
      exact l.2.2⟩
  left_inv μ := by
    apply Subtype.ext
    show Multiset.toFinsupp (((Multiset.sort ((Finsupp.toMultiset μ.1).map (· + 1)) (· ≥ ·) :
      List ℕ) : Multiset ℕ).map (· - 1)) = μ.1
    rw [Multiset.sort_eq, Multiset.map_map]
    have : ((Finsupp.toMultiset μ.1).map ((· - 1) ∘ (· + 1))) = Finsupp.toMultiset μ.1 := by
      conv => rhs; rw [← Multiset.map_id (Finsupp.toMultiset μ.1)]
      apply Multiset.map_congr rfl
      intro a _
      show a + 1 - 1 = a
      omega
    rw [this, Finsupp.toMultiset_toFinsupp]
  right_inv l := by
    apply Subtype.ext
    show Multiset.sort ((Finsupp.toMultiset (Multiset.toFinsupp ((l.1 : Multiset ℕ).map (· - 1)))).map
      (· + 1)) (· ≥ ·) = l.1
    rw [Multiset.toFinsupp_toMultiset, Multiset.map_map]
    have : ((l.1 : Multiset ℕ).map ((· + 1) ∘ (· - 1))) = (l.1 : Multiset ℕ) := by
      rw [Multiset.map_coe]
      congr 1
      rw [← List.map_map, pred_succ_list l.1 l.2.1.2]
    rw [this, sort_coe_eq l.1 l.2.1.1]

/-- the core bijection (charge shift + Frobenius coordinates) -/
noncomputable def eqM (k : ℤ) (E : ℕ) :
    {x : List ℕ × List ℕ // GoodP x ∧ ch x = k ∧ en x.1 x.2 = E} ≃
    {l : List ℕ // PT l ∧ (l.sum : ℤ) + k * (k - 1) / 2 = (E : ℤ)} where
  toFun x := ⟨toPart x.1, (toPart_spec x.1 x.2.1).1, by
      have h := (toPart_spec x.1 x.2.1).2.1
      rw [x.2.2.1, x.2.2.2] at h
      obtain ⟨t, ht⟩ : ∃ t, t = k * (k - 1) := ⟨_, rfl⟩
      have h3 : 2 * ((toPart x.1).sum : ℤ) + t = 2 * (E : ℤ) := by rw [ht]; exact h
      show ((toPart x.1).sum : ℤ) + k * (k - 1) / 2 = (E : ℤ)
      rw [← ht]
      omega⟩
  invFun l := ⟨ofPart k l.1, (ofPart_spec k l.1 l.2.1).1, (ofPart_spec k l.1 l.2.1).2.1, by
      have h := (ofPart_spec k l.1 l.2.1).2.2.2
      have h2 := l.2.2
      obtain ⟨t, ht⟩ : ∃ t, t = k * (k - 1) := ⟨_, rfl⟩
      have h3 : 2 * (en (ofPart k l.1).1 (ofPart k l.1).2 : ℤ) = 2 * (l.1.sum : ℤ) + t := by
        rw [ht]; exact h
      have h4 : (l.1.sum : ℤ) + t / 2 = (E : ℤ) := by rw [ht]; exact h2
      omega⟩
  left_inv x := by
    apply Subtype.ext
    show ofPart k (toPart x.1) = x.1
    have := (toPart_spec x.1 x.2.1).2.2
    rw [x.2.2.1] at this
    exact this
  right_inv l := by
    apply Subtype.ext
    exact (ofPart_spec k l.1 l.2.1).2.2.1

theorem part4 : ∀ (k : ℤ) (E : ℕ),
      Nonempty
        ({p : Finset ℕ × Finset ℕ //
          (p.1.card : ℤ) - (p.2.card : ℤ) = k ∧
          (∑ a ∈ p.1, a) + (∑ b ∈ p.2, (b + 1)) = E} ≃
         {μ : ℕ →₀ ℕ //
          ((μ.sum fun n m => (n + 1) * m : ℕ) : ℤ) + k * (k - 1) / 2 = (E : ℤ)}) :=
  fun k E => ⟨(eqL k E).trans ((eqM k E).trans (eqR k E).symm)⟩

/-! ## Part 5 -/

theorem lm_single (γ : ℤ →₀ ℂ) (j n : ℤ) : laurentMul γ (Finsupp.single j 1) n = γ (n - j) := by
  unfold laurentMul
  have h : ∀ (m : ℤ) (a : ℂ), ((Finsupp.single j (1 : ℂ)).sum fun k b => Finsupp.single (m + k) (a * b)) =
      Finsupp.single (m + j) a := by
    intro m a
    rw [Finsupp.sum_single_index (by simp), mul_one]
  simp only [h]
  rw [Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single (n - j)]
  · rw [Finsupp.single_apply, if_pos (by omega)]
  · intro b _ hb
    rw [Finsupp.single_apply, if_neg (by omega)]
  · intro hn
    rw [Finsupp.notMem_support_iff.mp hn]
    simp

theorem lm_coeff (γ v : ℤ →₀ ℂ) (n : ℤ) :
    laurentMul γ v n = γ.sum (fun m a => v.sum (fun k b => if m + k = n then a * b else 0)) := by
  unfold laurentMul
  rw [Finsupp.sum_apply]
  apply Finsupp.sum_congr
  intro m _
  rw [Finsupp.sum_apply]
  apply Finsupp.sum_congr
  intro k _
  rw [Finsupp.single_apply]

theorem part5 : ∀ γ : ℤ →₀ ℂ,
      ((∀ v : ℤ →₀ ℂ, (∀ m < 0, v m = 0) → ∀ m < 0, laurentMul γ v m = 0) ∧
       (∀ v : ℤ →₀ ℂ, (∀ m ≥ 0, v m = 0) → ∀ m ≥ 0, laurentMul γ v m = 0)) ↔
      (∀ m : ℤ, m ≠ 0 → γ m = 0) := by
  intro γ
  constructor
  · intro ⟨h1, h2⟩ m hm
    rcases lt_or_gt_of_ne hm with hm | hm
    · have := h1 (Finsupp.single 0 1) (fun n hn => by rw [Finsupp.single_apply, if_neg (by omega)]) m hm
      rw [lm_single] at this
      simpa using this
    · have := h2 (Finsupp.single (-1) 1) (fun n hn => by rw [Finsupp.single_apply, if_neg (by omega)])
        (m - 1) (by omega)
      rw [lm_single] at this
      simpa using this
  · intro h
    have key : ∀ v : ℤ →₀ ℂ, ∀ n, laurentMul γ v n = γ 0 * v n := by
      intro v n
      rw [lm_coeff, Finsupp.sum, Finset.sum_eq_single 0]
      · rw [Finsupp.sum, Finset.sum_eq_single n]
        · rw [if_pos (by omega)]
        · intro b _ hb; rw [if_neg (by omega)]
        · intro hn; rw [Finsupp.notMem_support_iff.mp hn]; simp
      · intro b _ hb
        rw [h b hb]
        simp
      · intro h0
        rw [Finsupp.notMem_support_iff.mp h0]
        simp
    refine ⟨fun v hv m hm => ?_, fun v hv m hm => ?_⟩
    · rw [key, hv m hm, mul_zero]
    · rw [key, hv m hm, mul_zero]

end OMA.S_mo_456658.D104
namespace OMA.S_mo_456658.D104

/-! ## The Sobolev form -/

theorem hz_left (g : ℕ →₀ ℂ) : h1Inner 0 g = 0 := by
  unfold h1Inner; exact Finsupp.sum_zero_index

theorem hz_right (f : ℕ →₀ ℂ) : h1Inner f 0 = 0 := by
  unfold h1Inner; simp

theorem ha_left (f₁ f₂ g : ℕ →₀ ℂ) : h1Inner (f₁ + f₂) g = h1Inner f₁ g + h1Inner f₂ g := by
  unfold h1Inner
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [star_add]; ring)

theorem ha_right (f g₁ g₂ : ℕ →₀ ℂ) : h1Inner f (g₁ + g₂) = h1Inner f g₁ + h1Inner f g₂ := by
  unfold h1Inner
  rw [← Finsupp.sum_add]
  apply Finsupp.sum_congr
  intro n _
  rw [Finsupp.add_apply]
  ring

theorem h_conj (f g : ℕ →₀ ℂ) : h1Inner g f = star (h1Inner f g) := by
  classical
  unfold h1Inner
  rw [Finsupp.sum_of_support_subset g (s := f.support ∪ g.support)
      (fun x hx => Finset.mem_union_right _ hx) _ (fun _ _ => by simp),
    Finsupp.sum_of_support_subset f (s := f.support ∪ g.support)
      (fun x hx => Finset.mem_union_left _ hx) _ (fun _ _ => by simp),
    star_sum]
  apply Finset.sum_congr rfl
  intro n _
  simp only [star_mul', star_star, star_natCast]
  ring

theorem star_half : star (1 / 2 : ℂ) = 1 / 2 := by
  first
  | simp
  | (rw [Complex.ext_iff]; simp [Complex.star_def])

theorem star_exp (z : ℂ) : star (Complex.exp z) = Complex.exp (star z) := by
  rw [Complex.star_def]; exact (Complex.exp_conj z).symm

/-! ## Part 1 -/

theorem p1a (g₁ g₂ : LU1) : ‖psCocycle g₁ g₂‖ = 1 := by
  unfold psCocycle
  rw [norm_mul, norm_zpow, Circle.norm_coe, one_zpow, one_mul, Complex.norm_exp]
  have hre : (star (h1Inner g₁.2.2 g₂.2.2) - h1Inner g₁.2.2 g₂.2.2).re = 0 := by
    simp [Complex.star_def]
  rw [h_conj g₁.2.2 g₂.2.2, Complex.mul_re, hre]
  simp

theorem p1b (g : LU1) : psCocycle lu1One g = 1 ∧ psCocycle g lu1One = 1 := by
  constructor
  · simp [psCocycle, lu1One, hz_left, hz_right]
  · simp [psCocycle, lu1One, hz_left, hz_right]

theorem exp_key (a b c A B C D : ℂ) (h : A + B = C + D) :
    a * Complex.exp A * (b * c * Complex.exp B) = a * b * Complex.exp C * (c * Complex.exp D) := by
  rw [show a * Complex.exp A * (b * c * Complex.exp B) = a * b * c * (Complex.exp A * Complex.exp B) by ring,
    ← Complex.exp_add, h, Complex.exp_add]
  ring

theorem p1c (g₁ g₂ g₃ : LU1) :
    psCocycle g₁ g₂ * psCocycle (lu1Mul g₁ g₂) g₃ =
      psCocycle g₁ (lu1Mul g₂ g₃) * psCocycle g₂ g₃ := by
  obtain ⟨l₁, w₁, f₁⟩ := g₁
  obtain ⟨l₂, w₂, f₂⟩ := g₂
  obtain ⟨l₃, w₃, f₃⟩ := g₃
  simp only [psCocycle, lu1Mul, Circle.coe_mul]
  have hl : (l₁ : ℂ) ≠ 0 := Circle.coe_ne_zero l₁
  rw [mul_zpow, zpow_add₀ hl]
  apply exp_key
  simp only [ha_left, ha_right]
  ring

theorem p1d : ¬ ∃ b : LU1 → ℂ, (∀ g, b g ≠ 0) ∧
    ∀ g₁ g₂, psCocycle g₁ g₂ * b (lu1Mul g₁ g₂) = b g₁ * b g₂ := by
  rintro ⟨b, hb0, hb⟩
  have hu : ((Circle.exp Real.pi : Circle) : ℂ) = -1 := by
    rw [Circle.coe_exp, Complex.exp_pi_mul_I]
  let g₁ : LU1 := (Circle.exp Real.pi, 0, 0)
  let g₂ : LU1 := (1, 1, 0)
  have e : lu1Mul g₁ g₂ = lu1Mul g₂ g₁ := by
    simp only [lu1Mul, g₁, g₂, mul_one, one_mul, zero_add, add_zero]
  have h1 := hb g₁ g₂
  have h2 := hb g₂ g₁
  rw [e] at h1
  have hc : psCocycle g₁ g₂ = psCocycle g₂ g₁ := by
    have : psCocycle g₁ g₂ * b (lu1Mul g₂ g₁) = psCocycle g₂ g₁ * b (lu1Mul g₂ g₁) := by
      rw [h1, h2, mul_comm]
    exact mul_right_cancel₀ (hb0 _) this
  have c1 : psCocycle g₁ g₂ = -1 := by
    simp only [psCocycle, g₁, g₂, hu, hz_left, hz_right, sub_self, mul_zero, Complex.exp_zero, mul_one,
      zpow_one]
  have c2 : psCocycle g₂ g₁ = 1 := by
    simp only [psCocycle, g₁, g₂, hz_left, hz_right, sub_self, mul_zero, Complex.exp_zero, mul_one,
      zpow_zero]
  rw [c1, c2] at hc
  norm_num at hc

/-! ## Part 2 -/

theorem act_single (g : LU1) (p : ℤ × (ℕ →₀ ℂ)) (c : ℂ) :
    basicAction g (Finsupp.single p c) =
      Finsupp.single (p.1 + g.2.1, p.2 + g.2.2)
        (c * ((g.1 : ℂ) ^ p.1 * Complex.exp (-(1 / 2 : ℂ) * h1Inner g.2.2 g.2.2 - h1Inner g.2.2 p.2))) := by
  unfold basicAction
  rw [Finsupp.lsum_single]
  simp only [LinearMap.smulRight_apply, LinearMap.id_apply, smul_smul, Finsupp.smul_single, smul_eq_mul,
    mul_one]

theorem p2a : basicAction lu1One = LinearMap.id := by
  apply Finsupp.lhom_ext
  intro p c
  rw [act_single, LinearMap.id_apply]
  simp [lu1One, hz_left, hz_right]

theorem p2b (g₁ g₂ : LU1) :
    (basicAction g₁).comp (basicAction g₂) = psCocycle g₁ g₂ • basicAction (lu1Mul g₁ g₂) := by
  apply Finsupp.lhom_ext
  intro p c
  obtain ⟨l₁, w₁, f₁⟩ := g₁
  obtain ⟨l₂, w₂, f₂⟩ := g₂
  obtain ⟨k, α⟩ := p
  rw [LinearMap.comp_apply, LinearMap.smul_apply, act_single, act_single, act_single, Finsupp.smul_single]
  simp only [lu1Mul, smul_eq_mul]
  have hidx : ((k + w₂ + w₁, α + f₂ + f₁) : ℤ × (ℕ →₀ ℂ)) = (k + (w₁ + w₂), α + (f₁ + f₂)) :=
    by rw [Prod.mk.injEq]; exact ⟨by ring, by abel⟩
  rw [hidx]
  congr 1
  have hl : (l₁ : ℂ) ≠ 0 := Circle.coe_ne_zero l₁
  simp only [psCocycle, Circle.coe_mul, mul_zpow, zpow_add₀ hl]
  have hE : (-(1 / 2 : ℂ) * h1Inner f₂ f₂ - h1Inner f₂ α) +
      (-(1 / 2 : ℂ) * h1Inner f₁ f₁ - h1Inner f₁ (α + f₂)) =
      (1 / 2 : ℂ) * (h1Inner f₂ f₁ - h1Inner f₁ f₂) +
      (-(1 / 2 : ℂ) * h1Inner (f₁ + f₂) (f₁ + f₂) - h1Inner (f₁ + f₂) α) := by
    simp only [ha_left, ha_right]
    ring
  calc c * ((l₂ : ℂ) ^ k * Complex.exp (-(1 / 2 : ℂ) * h1Inner f₂ f₂ - h1Inner f₂ α)) *
        ((l₁ : ℂ) ^ k * (l₁ : ℂ) ^ w₂ *
          Complex.exp (-(1 / 2 : ℂ) * h1Inner f₁ f₁ - h1Inner f₁ (α + f₂)))
      = c * (l₂ : ℂ) ^ k * (l₁ : ℂ) ^ k * (l₁ : ℂ) ^ w₂ *
          Complex.exp ((-(1 / 2 : ℂ) * h1Inner f₂ f₂ - h1Inner f₂ α) +
            (-(1 / 2 : ℂ) * h1Inner f₁ f₁ - h1Inner f₁ (α + f₂))) := by
        rw [Complex.exp_add]; ring
    _ = c * (l₂ : ℂ) ^ k * (l₁ : ℂ) ^ k * (l₁ : ℂ) ^ w₂ *
          Complex.exp ((1 / 2 : ℂ) * (h1Inner f₂ f₁ - h1Inner f₁ f₂) +
            (-(1 / 2 : ℂ) * h1Inner (f₁ + f₂) (f₁ + f₂) - h1Inner (f₁ + f₂) α)) := by rw [hE]
    _ = _ := by rw [Complex.exp_add]; ring

theorem B_single (p q : ℤ × (ℕ →₀ ℂ)) (a b : ℂ) :
    bargmannForm (Finsupp.single p a) (Finsupp.single q b) =
      if p.1 = q.1 then star a * b * Complex.exp (h1Inner p.2 q.2) else 0 := by
  unfold bargmannForm
  rw [Finsupp.sum_single_index, Finsupp.sum_single_index]
  · simp
  · simp

theorem B_zero_left (y : CohFock) : bargmannForm 0 y = 0 := by
  unfold bargmannForm; exact Finsupp.sum_zero_index

theorem B_zero_right (x : CohFock) : bargmannForm x 0 = 0 := by
  unfold bargmannForm; simp

theorem B_add_left (x₁ x₂ y : CohFock) :
    bargmannForm (x₁ + x₂) y = bargmannForm x₁ y + bargmannForm x₂ y := by
  unfold bargmannForm
  refine Finsupp.sum_add_index' (fun _ => by simp) (fun p a₁ a₂ => ?_)
  rw [← Finsupp.sum_add]
  apply Finsupp.sum_congr
  intro q _
  split_ifs
  · rw [star_add]; ring
  · simp

theorem B_add_right (x y₁ y₂ : CohFock) :
    bargmannForm x (y₁ + y₂) = bargmannForm x y₁ + bargmannForm x y₂ := by
  unfold bargmannForm
  rw [← Finsupp.sum_add]
  apply Finsupp.sum_congr
  intro p _
  refine Finsupp.sum_add_index' (fun _ => by simp) (fun q b₁ b₂ => ?_)
  split_ifs
  · ring
  · simp

theorem conj_circle_zpow (l : Circle) (k : ℤ) : star ((l : ℂ) ^ k) * (l : ℂ) ^ k = 1 := by
  rw [star_zpow₀, ← mul_zpow]
  have : star (l : ℂ) * (l : ℂ) = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe]
    simp
  rw [this, one_zpow]

theorem p2c (g : LU1) (x y : CohFock) :
    bargmannForm (basicAction g x) (basicAction g y) = bargmannForm x y := by
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero, B_zero_left, B_zero_left]
  | add x₁ x₂ ih₁ ih₂ => rw [map_add, B_add_left, B_add_left, ih₁, ih₂]
  | single p a =>
    induction y using Finsupp.induction_linear with
    | zero => rw [map_zero, B_zero_right, B_zero_right]
    | add y₁ y₂ ih₁ ih₂ => rw [map_add, B_add_right, B_add_right, ih₁, ih₂]
    | single q b =>
      rw [act_single, act_single, B_single, B_single]
      obtain ⟨l, w, f⟩ := g
      obtain ⟨k, α⟩ := p
      obtain ⟨k', β⟩ := q
      simp only
      by_cases hk : k = k'
      · subst hk
        rw [if_pos rfl, if_pos rfl]
        have hs1 : star (h1Inner f f) = h1Inner f f := (h_conj f f).symm
        have hs2 : star (h1Inner f α) = h1Inner α f := (h_conj f α).symm
        have hE : star (-(1 / 2 : ℂ) * h1Inner f f - h1Inner f α) +
            (-(1 / 2 : ℂ) * h1Inner f f - h1Inner f β) + h1Inner (α + f) (β + f) = h1Inner α β := by
          rw [star_sub, star_mul', star_neg, star_half, hs1, hs2]
          simp only [ha_left, ha_right]
          ring
        have hz := conj_circle_zpow l k
        rw [star_mul', star_mul', star_exp]
        calc star a * (star ((l : ℂ) ^ k) * Complex.exp (star (-(1 / 2 : ℂ) * h1Inner f f - h1Inner f α))) *
              (b * ((l : ℂ) ^ k * Complex.exp (-(1 / 2 : ℂ) * h1Inner f f - h1Inner f β))) *
              Complex.exp (h1Inner (α + f) (β + f))
            = star a * b * (star ((l : ℂ) ^ k) * (l : ℂ) ^ k) *
              Complex.exp (star (-(1 / 2 : ℂ) * h1Inner f f - h1Inner f α) +
                (-(1 / 2 : ℂ) * h1Inner f f - h1Inner f β) + h1Inner (α + f) (β + f)) := by
              rw [Complex.exp_add, Complex.exp_add]; ring
          _ = star a * b * Complex.exp (h1Inner α β) := by rw [hz, hE, mul_one]
      · rw [if_neg (fun h => hk (by omega)), if_neg hk]

theorem p2d (k : ℤ) (α : ℕ →₀ ℂ) : ∃ c : ℂ, c ≠ 0 ∧
    basicAction (1, k, α) (Finsupp.single (0, 0) 1) = c • Finsupp.single (k, α) 1 := by
  refine ⟨Complex.exp (-(1 / 2 : ℂ) * h1Inner α α - h1Inner α 0), Complex.exp_ne_zero _, ?_⟩
  rw [act_single, Finsupp.smul_single]
  simp

end OMA.S_mo_456658.D104
namespace OMA.S_mo_456658.D104

/-! ## Part 3 -/

theorem J0_single (k : ℤ) (P : MvPolynomial ℕ ℂ) :
    opJ0 (Finsupp.single k P) = Finsupp.single k ((k : ℂ) • P) := by
  simp [opJ0, Finsupp.lsum_single]

theorem JN_single (n : ℕ) (k : ℤ) (P : MvPolynomial ℕ ℂ) :
    opJNeg n (Finsupp.single k P) = Finsupp.single k (MvPolynomial.X n * P) := by
  simp [opJNeg, Finsupp.lsum_single]

theorem JP_single (n : ℕ) (k : ℤ) (P : MvPolynomial ℕ ℂ) :
    opJPos n (Finsupp.single k P) =
      Finsupp.single k (((n + 1 : ℕ) : ℂ) • MvPolynomial.pderiv n P) := by
  simp [opJPos, Finsupp.lsum_single]

theorem S_single (w k : ℤ) (P : MvPolynomial ℕ ℂ) :
    opShift w (Finsupp.single k P) = Finsupp.single (k + w) P := by
  simp [opShift, Finsupp.lsum_single]

theorem pderiv_comm (a b : ℕ) (P : MvPolynomial ℕ ℂ) :
    MvPolynomial.pderiv a (MvPolynomial.pderiv b P) = MvPolynomial.pderiv b (MvPolynomial.pderiv a P) := by
  classical
  ext m
  rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv,
    MvPolynomial.coeff_pderiv, add_right_comm m (Finsupp.single a 1) (Finsupp.single b 1)]
  by_cases hab : a = b
  · subst hab; ring
  · simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg hab, if_neg (Ne.symm hab), add_zero]
    ring

theorem p3a (m n : ℕ) :
    (opJPos m).comp (opJNeg n) - (opJNeg n).comp (opJPos m) =
      (if m = n then ((m + 1 : ℕ) : ℂ) else 0) • LinearMap.id := by
  classical
  apply Finsupp.lhom_ext
  intro k P
  rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, JN_single, JP_single, JP_single,
    JN_single, LinearMap.smul_apply, LinearMap.id_apply, Finsupp.smul_single, ← Finsupp.single_sub]
  congr 1
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  by_cases hmn : m = n
  · subst hmn
    rw [MvPolynomial.pderiv_X_self, mul_one, if_pos rfl, smul_add, mul_smul_comm]
    abel
  · rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hmn), mul_zero, add_zero, if_neg hmn, zero_smul,
      mul_smul_comm, sub_self]

theorem p3b (m n : ℕ) : (opJPos m).comp (opJPos n) = (opJPos n).comp (opJPos m) := by
  apply Finsupp.lhom_ext
  intro k P
  rw [LinearMap.comp_apply, LinearMap.comp_apply, JP_single, JP_single, JP_single, JP_single]
  congr 1
  rw [Derivation.map_smul, Derivation.map_smul, smul_smul, smul_smul, pderiv_comm m n P,
    mul_comm ((m + 1 : ℕ) : ℂ)]

theorem p3c (m n : ℕ) : (opJNeg m).comp (opJNeg n) = (opJNeg n).comp (opJNeg m) := by
  apply Finsupp.lhom_ext
  intro k P
  rw [LinearMap.comp_apply, LinearMap.comp_apply, JN_single, JN_single, JN_single, JN_single,
    mul_left_comm]

theorem p3d (w : ℤ) : opJ0.comp (opShift w) - (opShift w).comp opJ0 = (w : ℂ) • opShift w := by
  apply Finsupp.lhom_ext
  intro k P
  rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, S_single, J0_single, J0_single,
    S_single, LinearMap.smul_apply, S_single, Finsupp.smul_single, ← Finsupp.single_sub, ← sub_smul]
  congr 1
  congr 1
  push_cast
  ring

theorem J0_apply (x : AlgFock) (j : ℤ) : opJ0 x j = (j : ℂ) • x j := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, Finsupp.add_apply, Finsupp.add_apply, hx, hy, smul_add]
  | single k P =>
    rw [J0_single, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · rw [h]
    · rw [smul_zero]

/-- a nonzero invariant subspace contains a vector of a single charge -/
theorem isolate (W : Submodule ℂ AlgFock) (hJ0 : ∀ x ∈ W, opJ0 x ∈ W) :
    ∀ (N : ℕ) (x : AlgFock), x ∈ W → x ≠ 0 → x.support.card ≤ N →
      ∃ (k : ℤ) (P : MvPolynomial ℕ ℂ), P ≠ 0 ∧ Finsupp.single k P ∈ W := by
  classical
  intro N
  induction N with
  | zero =>
    intro x _ hx hc
    exact absurd (Finsupp.support_eq_empty.mp (Finset.card_eq_zero.mp (Nat.le_zero.mp hc))) hx
  | succ N ih =>
    intro x hxW hx hc
    obtain ⟨k₁, hk₁⟩ := Finsupp.support_nonempty_iff.mpr hx
    by_cases hsub : x.support ⊆ {k₁}
    · refine ⟨k₁, x k₁, Finsupp.mem_support_iff.mp hk₁, ?_⟩
      rw [← Finsupp.support_subset_singleton.mp hsub]
      exact hxW
    · obtain ⟨k₂, hk₂, hne⟩ := Finset.not_subset.mp hsub
      rw [Finset.mem_singleton] at hne
      let y := opJ0 x - (k₁ : ℂ) • x
      have hyW : y ∈ W := W.sub_mem (hJ0 x hxW) (W.smul_mem _ hxW)
      have hy : ∀ j, y j = ((j : ℂ) - k₁) • x j := by
        intro j
        show (opJ0 x - (k₁ : ℂ) • x) j = _
        rw [Finsupp.sub_apply, Finsupp.smul_apply, J0_apply, sub_smul]
      have hy0 : y ≠ 0 := by
        intro h0
        have := hy k₂
        rw [h0, Finsupp.zero_apply] at this
        have hk : ((k₂ : ℂ) - k₁) ≠ 0 := by
          rw [sub_ne_zero]; exact_mod_cast hne
        exact (Finsupp.mem_support_iff.mp hk₂) ((smul_eq_zero.mp this.symm).resolve_left hk)
      have hsupp : y.support ⊆ x.support.erase k₁ := by
        intro j hj
        rw [Finsupp.mem_support_iff, hy] at hj
        rw [Finset.mem_erase, Finsupp.mem_support_iff]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · subst h; apply hj; rw [sub_self, zero_smul]
        · apply hj; rw [h, smul_zero]
      have hcard : y.support.card ≤ N := by
        have h1 := Finset.card_le_card hsupp
        rw [Finset.card_erase_of_mem hk₁] at h1
        omega
      exact ih y hyW hy0 hcard

theorem degree_drop (P : MvPolynomial ℕ ℂ) (hP : 0 < P.totalDegree) :
    ∃ i, MvPolynomial.pderiv i P ≠ 0 ∧ (MvPolynomial.pderiv i P).totalDegree < P.totalDegree := by
  classical
  have hP0 : P ≠ 0 := by
    intro h; rw [h, MvPolynomial.totalDegree_zero] at hP; exact Nat.lt_irrefl 0 hP
  have hne : P.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h; exact hP0 (MvPolynomial.support_eq_empty.mp h)
  obtain ⟨s, hs, hsd⟩ := Finset.exists_mem_eq_sup P.support hne (fun s => s.sum fun _ e => e)
  have hdeg : P.totalDegree = s.sum fun _ e => e := hsd
  have hs0 : s ≠ 0 := by
    intro h; rw [hdeg, h] at hP; simp at hP
  obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 := by
    by_contra h; push_neg at h; exact hs0 (Finsupp.ext h)
  have hle : Finsupp.single i 1 ≤ s := by
    rw [Finsupp.single_le_iff]; omega
  have hsum : ∀ t : ℕ →₀ ℕ, ((t + Finsupp.single i 1).sum fun _ e => e) = (t.sum fun _ e => e) + 1 := by
    intro t
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  refine ⟨i, ?_, ?_⟩
  · rw [MvPolynomial.ne_zero_iff]
    refine ⟨s - Finsupp.single i 1, ?_⟩
    rw [MvPolynomial.coeff_pderiv, tsub_add_cancel_of_le hle]
    refine mul_ne_zero (MvPolynomial.mem_support_iff.mp hs) ?_
    exact_mod_cast Nat.succ_ne_zero ((s - Finsupp.single i 1 : ℕ →₀ ℕ) i)
  · have hb : (MvPolynomial.pderiv i P).totalDegree ≤ P.totalDegree - 1 := by
      show (MvPolynomial.pderiv i P).support.sup (fun s => s.sum fun _ e => e) ≤ _
      apply Finset.sup_le
      intro t ht
      have h1 : MvPolynomial.coeff (t + Finsupp.single i 1) P ≠ 0 := by
        intro h0
        apply MvPolynomial.mem_support_iff.mp ht
        rw [MvPolynomial.coeff_pderiv, h0, zero_mul]
      have h2 := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr h1)
      rw [hsum] at h2
      omega
    omega

theorem p3e (W : Submodule ℂ AlgFock) (hW : W ≠ ⊥)
    (hJ0 : ∀ x ∈ W, opJ0 x ∈ W) (hJN : ∀ n : ℕ, ∀ x ∈ W, opJNeg n x ∈ W)
    (hJP : ∀ n : ℕ, ∀ x ∈ W, opJPos n x ∈ W) (hS : ∀ w : ℤ, ∀ x ∈ W, opShift w x ∈ W) : W = ⊤ := by
  classical
  obtain ⟨x, hxW, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  obtain ⟨k, P, hP, hkP⟩ := isolate W hJ0 _ x hxW hx (Nat.le_refl _)
  -- reduce to a constant
  have hconst : ∀ (N : ℕ) (Q : MvPolynomial ℕ ℂ), Q ≠ 0 → Q.totalDegree ≤ N →
      Finsupp.single k Q ∈ W → Finsupp.single k (1 : MvPolynomial ℕ ℂ) ∈ W := by
    intro N
    induction N with
    | zero =>
      intro Q hQ hd hQW
      obtain ⟨c, rfl⟩ : ∃ c, Q = MvPolynomial.C c :=
        ⟨_, MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hd)⟩
      have hc : c ≠ 0 := by
        intro h; apply hQ; rw [h, MvPolynomial.C_0]
      have := W.smul_mem c⁻¹ hQW
      rw [Finsupp.smul_single, MvPolynomial.smul_eq_C_mul, ← MvPolynomial.C_mul,
        inv_mul_cancel₀ hc, MvPolynomial.C_1] at this
      exact this
    | succ N ih =>
      intro Q hQ hd hQW
      by_cases h0 : Q.totalDegree = 0
      · exact ih Q hQ (by omega) hQW
      · obtain ⟨i, hi, hlt⟩ := degree_drop Q (Nat.pos_of_ne_zero h0)
        have hmem := W.smul_mem (((i + 1 : ℕ) : ℂ))⁻¹ (hJP i _ hQW)
        rw [JP_single, Finsupp.smul_single, smul_smul,
          inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero i), one_smul] at hmem
        exact ih _ hi (by omega) hmem
  have h1 := hconst _ P hP (Nat.le_refl _) hkP
  -- all monomials at charge k
  have hmono : ∀ s : ℕ →₀ ℕ, Finsupp.single k (MvPolynomial.monomial s (1 : ℂ)) ∈ W := by
    intro s
    induction s using Finsupp.induction with
    | zero => rw [MvPolynomial.monomial_zero', MvPolynomial.C_1]; exact h1
    | single_add n e s _ he ih =>
      rw [MvPolynomial.monomial_single_add]
      clear he
      induction e with
      | zero => rw [pow_zero, one_mul]; exact ih
      | succ e ihe =>
        have := hJN n _ ihe
        rw [JN_single, ← mul_assoc, ← pow_succ'] at this
        exact this
  -- every polynomial at every charge
  have hall : ∀ (j : ℤ) (Q : MvPolynomial ℕ ℂ), Finsupp.single j Q ∈ W := by
    intro j Q
    induction Q using MvPolynomial.induction_on' with
    | monomial s a =>
      have := hS (j - k) _ (W.smul_mem a (hmono s))
      rw [Finsupp.smul_single, MvPolynomial.smul_monomial, smul_eq_mul, mul_one, S_single,
        add_sub_cancel] at this
      exact this
    | add p q hp hq => rw [Finsupp.single_add]; exact W.add_mem hp hq
  rw [eq_top_iff]
  intro y hy
  clear hy
  induction y using Finsupp.induction_linear with
  | zero => exact W.zero_mem
  | add y₁ y₂ h₁ h₂ => exact W.add_mem h₁ h₂
  | single j Q => exact hall j Q

end OMA.S_mo_456658.D104

theorem OMA.solution : type_of% @OMA.S_mo_456658.main :=
  ⟨⟨OMA.S_mo_456658.D104.p1a, OMA.S_mo_456658.D104.p1b, OMA.S_mo_456658.D104.p1c,
      OMA.S_mo_456658.D104.p1d⟩,
    ⟨OMA.S_mo_456658.D104.p2a, OMA.S_mo_456658.D104.p2b, OMA.S_mo_456658.D104.p2c,
      OMA.S_mo_456658.D104.p2d⟩,
    ⟨OMA.S_mo_456658.D104.p3a, OMA.S_mo_456658.D104.p3b, OMA.S_mo_456658.D104.p3c,
      OMA.S_mo_456658.D104.p3d, OMA.S_mo_456658.D104.p3e⟩,
    OMA.S_mo_456658.D104.part4, OMA.S_mo_456658.D104.part5⟩
