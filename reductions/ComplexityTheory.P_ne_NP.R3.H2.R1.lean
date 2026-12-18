import OMAReductions.R_ComplexityTheory_P_ne_NP_R3

/-!
# Gap-MCSP magnification via anti-checker circuits and circuit consistency (OPS 2021, Section 4.1)

Splits `OMA.R_ComplexityTheory_P_ne_NP_R3.H2` into two hypotheses:
- `H1`: The circuit-consistency decision problem (`consistLang`) on unary-encoded arity `n`,
  size bound `s`, and query-answer pairs lies in `NP`.
- `H2`: The constructive anti-checker circuit lemma (Oliveira–Pich–Santhanam 2021, Lemma 17):
  under `NP ⊆ P/poly`, for every sufficiently large reciprocal exponent `q` and arity `n = q * m`,
  a multi-output circuit of size `≤ 2^n * 2^(k*m)` outputs `r ≤ 2^(k*m)` query-answer pairs that
  distinguish every truth table of circuit complexity `> 2^m` from all circuits of size
  `≤ 2^m / (10 * n)`.

`main` composes the anti-checker circuit from `H2` with the polynomial-size circuit for
`consistLang` obtained from `H1` and `NP ⊆ P/poly`, producing the `N^(11/10)`-size Gap-MCSP solver
(`c.1.length ^ 10 ≤ 2 ^ (11 * n)`).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R3_H2_R1

open ComplexityTheory

/-- Circuit-consistency for unary-encoded arity, size bound, and query-answer pairs lies in `NP`. -/
def H1 : Prop :=
  let Circuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ
  let valid := fun (n : ℕ) (c : Circuit) =>
    c.2 < n + c.1.length ∧ ∀ i (hi : i < c.1.length),
      let g := c.1[i]
      g.2.1 < n + i ∧ g.2.2 < n + i
  let run := fun (c : Circuit) (x : List Bool) =>
    let wires := c.1.foldl (fun (w : List Bool) g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
    wires[c.2]?.getD false
  let enc := fun (n s : ℕ) (pairs : List (List Bool × Bool)) =>
    List.replicate n true ++ [false] ++ List.replicate s true ++ [false] ++
      pairs.flatMap (fun p => true :: (p.1 ++ [p.2])) ++ [false]
  let P : List Bool → Prop := fun z =>
    ∃ n s : ℕ, ∃ pairs : List (List Bool × Bool),
      (∀ p ∈ pairs, p.1.length = n) ∧ z = enc n s pairs ∧
      ∃ c : Circuit, valid n c ∧ c.1.length ≤ s ∧ ∀ p ∈ pairs, run c p.1 = p.2
  (fun z => @decide (P z) (Classical.propDecidable _)) ∈ NP

/-- Constructive anti-checker circuit lemma (Oliveira–Pich–Santhanam 2021, Lemma 17). -/
def H2 : Prop :=
  let Circuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ
  let valid := fun (n : ℕ) (c : Circuit) =>
    c.2 < n + c.1.length ∧ ∀ i (hi : i < c.1.length),
      let g := c.1[i]
      g.2.1 < n + i ∧ g.2.2 < n + i
  let wires := fun (gs : List ((Bool → Bool → Bool) × ℕ × ℕ)) (x : List Bool) =>
    gs.foldl (fun (w : List Bool) g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
  let run := fun (c : Circuit) (x : List Bool) => (wires c.1 x)[c.2]?.getD false
  let small := fun (n bound : ℕ) (table : List Bool) =>
    ∃ c : Circuit, valid n c ∧ c.1.length ≤ bound ∧
      ∀ x : List Bool, x.length = n →
        run c x = (table[x.foldl (fun a b => 2 * a + cond b 1 0) 0]?).getD false
  let chunk : ℕ → ℕ → List Bool → List (List Bool × Bool) := fun n =>
    Nat.rec (fun _ => []) (fun _ ih bs => (bs.take n, (bs.drop n).headD false) :: ih (bs.drop (n + 1)))
  (∀ L : DecisionProblem, L ∈ NP →
    ∃ A d : ℕ, ∀ n : ℕ, 0 < n →
      ∃ c : Circuit, valid n c ∧ c.1.length ≤ A * (n + 1) ^ d ∧
        ∀ x : List Bool, x.length = n → run c x = L x) →
  ∃ k : ℕ, 1 ≤ k ∧ ∀ q : ℕ, 2 ≤ q → ∃ m₁ : ℕ, 1 ≤ m₁ ∧ ∀ m ≥ m₁,
    let n := q * m
    ∃ (r : ℕ) (gates : List ((Bool → Bool → Bool) × ℕ × ℕ)) (outs : List ℕ),
      r ≤ 2 ^ (k * m) ∧ outs.length = r * (n + 1) ∧
      (∀ o ∈ outs, o < 2 ^ n + gates.length) ∧
      (∀ i (hi : i < gates.length),
        let g := gates[i]; g.2.1 < 2 ^ n + i ∧ g.2.2 < 2 ^ n + i) ∧
      gates.length ≤ 2 ^ n * 2 ^ (k * m) ∧
      ∀ table : List Bool, table.length = 2 ^ n →
        let pairs := chunk n r (outs.map fun o => (wires gates table)[o]?.getD false)
        (∀ p ∈ pairs, p.2 = (table[p.1.foldl (fun a b => 2 * a + cond b 1 0) 0]?).getD false) ∧
        (¬ small n (2 ^ m) table →
          ¬ ∃ c : Circuit, valid n c ∧ c.1.length ≤ 2 ^ m / (10 * n) ∧
            ∀ p ∈ pairs, run c p.1 = p.2)

section Helpers

private abbrev Gate := (Bool → Bool → Bool) × ℕ × ℕ

private def evalWires (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun (w : List Bool) g =>
    w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x

private def encConsist (n s : ℕ) (pairs : List (List Bool × Bool)) : List Bool :=
  List.replicate n true ++ [false] ++ List.replicate s true ++ [false] ++
    pairs.flatMap (fun p => true :: (p.1 ++ [p.2])) ++ [false]

private def chunkBits (n : ℕ) : ℕ → List Bool → List (List Bool × Bool) :=
  Nat.rec (fun _ => []) (fun _ ih bs => (bs.take n, (bs.drop n).headD false) :: ih (bs.drop (n + 1)))

private def chunkWires (cTrue cFalse n : ℕ) : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | r + 1, os => cTrue :: (os.take n ++ [(os.drop n).headD cFalse]) ++ chunkWires cTrue cFalse n r (os.drop (n + 1))

private lemma replicate_true_false_inj :
    ∀ {a b : ℕ} {l₁ l₂ : List Bool},
      List.replicate a true ++ false :: l₁ = List.replicate b true ++ false :: l₂ →
      a = b ∧ l₁ = l₂
  | 0, 0, _, _, h => by simpa using h
  | 0, _ + 1, _, _, h => by simp [List.replicate_succ] at h
  | _ + 1, 0, _, _, h => by simp [List.replicate_succ] at h
  | a + 1, b + 1, l₁, l₂, h => by
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨hab, hl⟩ := replicate_true_false_inj h
      exact ⟨congrArg Nat.succ hab, hl⟩

private lemma pairs_flatMap_inj (n : ℕ) :
    ∀ {p₁ p₂ : List (List Bool × Bool)},
      (∀ p ∈ p₁, p.1.length = n) →
      (∀ p ∈ p₂, p.1.length = n) →
      p₁.flatMap (fun p => true :: (p.1 ++ [p.2])) ++ [false] =
        p₂.flatMap (fun p => true :: (p.1 ++ [p.2])) ++ [false] →
      p₁ = p₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | (x₁, b₁) :: t₁, (x₂, b₂) :: t₂, hp₁, hp₂, h => by
      simp only [List.flatMap_cons, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      have hx₁ : x₁.length = n := hp₁ (x₁, b₁) (List.mem_cons_self ..)
      have hx₂ : x₂.length = n := hp₂ (x₂, b₂) (List.mem_cons_self ..)
      have h1 : x₁ = x₂ ∧ b₁ :: (t₁.flatMap (fun p => true :: (p.1 ++ [p.2])) ++ [false]) =
          b₂ :: (t₂.flatMap (fun p => true :: (p.1 ++ [p.2])) ++ [false]) :=
        List.append_inj h (hx₁.trans hx₂.symm)
      obtain ⟨rfl, htail⟩ := h1
      simp only [List.cons.injEq] at htail
      obtain ⟨rfl, ht⟩ := htail
      have hrec := pairs_flatMap_inj n
        (fun p hp => hp₁ p (List.mem_cons_of_mem _ hp))
        (fun p hp => hp₂ p (List.mem_cons_of_mem _ hp)) ht
      rw [hrec]

private lemma encConsist_inj {n₁ s₁ n₂ s₂ : ℕ} {p₁ p₂ : List (List Bool × Bool)}
    (hp₁ : ∀ p ∈ p₁, p.1.length = n₁) (hp₂ : ∀ p ∈ p₂, p.1.length = n₂)
    (h : encConsist n₁ s₁ p₁ = encConsist n₂ s₂ p₂) :
    n₁ = n₂ ∧ s₁ = s₂ ∧ p₁ = p₂ := by
  unfold encConsist at h
  simp only [List.append_assoc, List.singleton_append] at h
  obtain ⟨rfl, h1⟩ := replicate_true_false_inj h
  obtain ⟨rfl, h2⟩ := replicate_true_false_inj h1
  exact ⟨rfl, rfl, pairs_flatMap_inj n₁ hp₁ hp₂ h2⟩

private lemma chunkBits_mem_len (n : ℕ) :
    ∀ (r : ℕ) (bs : List Bool), bs.length = r * (n + 1) →
      ∀ p ∈ chunkBits n r bs, p.1.length = n
  | 0, _, _, _, hp => by simp [chunkBits] at hp
  | r + 1, bs, hbs, p, hp => by
      simp only [chunkBits, List.mem_cons] at hp
      rcases hp with rfl | hmem
      · simp only [List.length_take]
        have : n ≤ bs.length := by rw [hbs]; nlinarith
        omega
      · refine chunkBits_mem_len n r (bs.drop (n + 1)) ?_ p hmem
        simp only [List.length_drop, hbs]
        ring_nf
        omega

private lemma chunkWires_length (cTrue cFalse n : ℕ) :
    ∀ (r : ℕ) (os : List ℕ), os.length = r * (n + 1) →
      (chunkWires cTrue cFalse n r os).length = r * (n + 2)
  | 0, _, _ => by simp [chunkWires]
  | r + 1, os, hos => by
      have hn : n ≤ os.length := by rw [hos]; nlinarith
      have hdrop : (os.drop (n + 1)).length = r * (n + 1) := by
        simp only [List.length_drop, hos]
        ring_nf
        omega
      have hrec := chunkWires_length cTrue cFalse n r (os.drop (n + 1)) hdrop
      simp only [chunkWires, List.length_cons, List.length_append, List.length_take,
        List.length_nil, hrec]
      have hmin : min n os.length = n := Nat.min_eq_left hn
      rw [hmin]
      ring

private lemma chunkWires_mem (cTrue cFalse n : ℕ) :
    ∀ (r : ℕ) (os : List ℕ) (o : ℕ),
      o ∈ chunkWires cTrue cFalse n r os → o = cTrue ∨ o = cFalse ∨ o ∈ os
  | 0, _, _, ho => by simp [chunkWires] at ho
  | r + 1, os, o, ho => by
      simp only [chunkWires, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ho
      rcases ho with (rfl | h1 | rfl) | h2
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (List.mem_of_mem_take h1))
      · cases hhd : os.drop n with
        | nil => exact Or.inr (Or.inl rfl)
        | cons x xs =>
            exact Or.inr (Or.inr (List.mem_of_mem_drop (by rw [hhd]; exact List.mem_cons_self ..)))
      · rcases chunkWires_mem cTrue cFalse n r (os.drop (n + 1)) o h2 with rfl | rfl | hm
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (List.mem_of_mem_drop hm))

private lemma chunkWires_map (f : ℕ → Bool) (cTrue cFalse n : ℕ)
    (hT : f cTrue = true) (hF : f cFalse = false) :
    ∀ (r : ℕ) (os : List ℕ),
      (chunkWires cTrue cFalse n r os).map f =
        (chunkBits n r (os.map f)).flatMap (fun p => true :: (p.1 ++ [p.2]))
  | 0, _ => by simp [chunkWires, chunkBits]
  | r + 1, os => by
      have hhead : f ((os.drop n).headD cFalse) = ((os.drop n).map f).headD false := by
        cases os.drop n with
        | nil => simp [hF]
        | cons x xs => simp
      have hrec := chunkWires_map f cTrue cFalse n hT hF r (os.drop (n + 1))
      have hcb : chunkBits n (r + 1) (os.map f) =
          ((os.map f).take n, ((os.map f).drop n).headD false) ::
            chunkBits n r ((os.map f).drop (n + 1)) := rfl
      rw [hcb]
      simp only [chunkWires, List.map_cons, List.map_append, List.map_nil,
        List.flatMap_cons, List.cons_append, List.append_assoc, hT, List.map_take,
        List.map_drop, hhead, hrec]

private lemma evalWires_length (gs : List Gate) (x : List Bool) :
    (evalWires gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [evalWires]
  | cons g gs ih =>
      simp only [evalWires, List.foldl_cons]
      have := ih (x ++ [g.1 (x[g.2.1]?.getD false) (x[g.2.2]?.getD false)])
      simp only [evalWires, List.length_append, List.length_singleton] at this
      simp only [List.length_cons]
      omega

private lemma evalWires_append (gs₁ gs₂ : List Gate) (x : List Bool) :
    evalWires (gs₁ ++ gs₂) x = evalWires gs₂ (evalWires gs₁ x) := by
  simp [evalWires, List.foldl_append]

private lemma evalWires_prefix (gs : List Gate) (x : List Bool) :
    ∀ i < x.length, (evalWires gs x)[i]? = x[i]? := by
  induction gs generalizing x with
  | nil => intro i _; rfl
  | cons g gs ih =>
      intro i hi
      have hstep : evalWires (g :: gs) x =
          evalWires gs (x ++ [g.1 (x[g.2.1]?.getD false) (x[g.2.2]?.getD false)]) := rfl
      rw [hstep]
      have hi' : i < (x ++ [g.1 (x[g.2.1]?.getD false) (x[g.2.2]?.getD false)]).length := by
        simp; omega
      rw [ih _ i hi', List.getElem?_append_left hi]

private lemma evalWires_remap (base L : ℕ) (inWires : List ℕ) (w0 : List Bool)
    (hw0 : w0.length = base) (hL : inWires.length = L)
    (hin : ∀ o ∈ inWires, o < base) :
    let remap := fun idx => if idx < L then inWires[idx]?.getD 0 else base + (idx - L)
    let z := inWires.map (fun o => w0[o]?.getD false)
    ∀ (gs : List Gate),
      (∀ i (hi : i < gs.length), gs[i].2.1 < L + i ∧ gs[i].2.2 < L + i) →
      ∀ idx < L + gs.length,
        (evalWires (gs.map fun g => (g.1, remap g.2.1, remap g.2.2)) w0)[remap idx]?.getD false =
          (evalWires gs z)[idx]?.getD false := by
  intro remap z gs
  induction gs using List.reverseRecOn with
  | nil =>
      intro _ idx hidx
      simp only [List.length_nil, Nat.add_zero] at hidx
      simp only [List.map_nil, evalWires, List.foldl_nil, remap, if_pos hidx, z]
      have hidx' : idx < inWires.length := by omega
      rw [List.getElem?_map, List.getElem?_eq_getElem hidx']
      simp
  | append_singleton gs g ih =>
      intro hvalid idx hidx
      have hvalid_gs : ∀ i (hi : i < gs.length), gs[i].2.1 < L + i ∧ gs[i].2.2 < L + i := by
        intro i hi
        have hi' : i < (gs ++ [g]).length := by simp; omega
        have hv := hvalid i hi'
        simpa [List.getElem_append_left hi] using hv
      have hvalid_g : g.2.1 < L + gs.length ∧ g.2.2 < L + gs.length := by
        have hi' : gs.length < (gs ++ [g]).length := by simp
        have hv := hvalid gs.length hi'
        simpa using hv
      set w1 := evalWires (gs.map fun g => (g.1, remap g.2.1, remap g.2.2)) w0
      set w2 := evalWires gs z
      have hw1_len : w1.length = base + gs.length := by
        simp [w1, evalWires_length, hw0]
      have hw2_len : w2.length = L + gs.length := by
        simp [w2, evalWires_length, z, hL]
      have hbit :
          g.1 (w1[remap g.2.1]?.getD false) (w1[remap g.2.2]?.getD false) =
            g.1 (w2[g.2.1]?.getD false) (w2[g.2.2]?.getD false) := by
        rw [ih hvalid_gs g.2.1 hvalid_g.1, ih hvalid_gs g.2.2 hvalid_g.2]
      have hstep1 : evalWires ((gs ++ [g]).map fun g => (g.1, remap g.2.1, remap g.2.2)) w0 =
          w1 ++ [g.1 (w1[remap g.2.1]?.getD false) (w1[remap g.2.2]?.getD false)] := by
        simp [w1, List.map_append, evalWires]
      have hstep2 : evalWires (gs ++ [g]) z =
          w2 ++ [g.1 (w2[g.2.1]?.getD false) (w2[g.2.2]?.getD false)] := by
        simp [w2, evalWires]
      rw [hstep1, hstep2, hbit]
      have hidx_le : idx ≤ L + gs.length := by simp at hidx; omega
      rcases lt_or_eq_of_le hidx_le with hlt | rfl
      · have hrm_lt : remap idx < base + gs.length := by
          dsimp only [remap]
          split_ifs with h1
          · have h1' : idx < inWires.length := by omega
            rw [List.getElem?_eq_getElem h1']
            simp only [Option.getD_some]
            exact Nat.lt_of_lt_of_le (hin _ (List.getElem_mem h1')) (Nat.le_add_right _ _)
          · omega
        rw [List.getElem?_append_left (by omega : remap idx < w1.length),
            List.getElem?_append_left (by omega : idx < w2.length)]
        exact ih hvalid_gs idx hlt
      · have hrm_eq : remap (L + gs.length) = base + gs.length := by
          dsimp only [remap]
          rw [if_neg (by omega)]
          omega
        rw [hrm_eq, ← hw1_len, ← hw2_len, List.getElem?_append_right le_rfl,
            List.getElem?_append_right le_rfl, Nat.sub_self, Nat.sub_self]

private lemma sq_le_two_pow : ∀ m : ℕ, 4 ≤ m → m * m ≤ 2 ^ m
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by decide
  | m + 5, _ => by
      have ih := sq_le_two_pow (m + 4) (by omega)
      have hpow : 2 ^ (m + 5) = 2 * 2 ^ (m + 4) := by
        rw [show m + 5 = (m + 4) + 1 by omega, pow_succ, mul_comm]
      rw [hpow]
      nlinarith

end Helpers

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R3.H2 := by
  intro hH1 hH2 npCircuits
  let Pcons : List Bool → Prop := fun z =>
    ∃ n s : ℕ, ∃ pairs : List (List Bool × Bool),
      (∀ p ∈ pairs, p.1.length = n) ∧ z = encConsist n s pairs ∧
      ∃ c : List Gate × ℕ,
        (c.2 < n + c.1.length ∧ ∀ i (hi : i < c.1.length),
          let g := c.1[i]; g.2.1 < n + i ∧ g.2.2 < n + i) ∧
        c.1.length ≤ s ∧ ∀ p ∈ pairs, (evalWires c.1 p.1)[c.2]?.getD false = p.2
  let Lcons : DecisionProblem := fun z => @decide (Pcons z) (Classical.propDecidable _)
  have hLcons_NP : Lcons ∈ NP := hH1
  obtain ⟨A, d, hConsCir⟩ := npCircuits Lcons hLcons_NP
  obtain ⟨k, hk1, hAnti⟩ := hH2 npCircuits
  refine ⟨max (10 * k + 10) (d * (k + 1) + 2), by omega, fun q hq => ?_⟩
  have hq2 : 2 ≤ q := by omega
  obtain ⟨m₁, hm₁, hAntiQ⟩ := hAnti q hq2
  refine ⟨max m₁ (max 4 (max (A + 2) (2 * q + 7))), by omega, fun m hm => ?_⟩
  have hm_m1 : m₁ ≤ m := le_trans (le_max_left _ _) hm
  have hm_4 : 4 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hm_A : A + 2 ≤ m :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hm
  have hm_q : 2 * q + 7 ≤ m :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hm
  let n := q * m
  let s := 2 ^ m / (10 * n)
  obtain ⟨r, gates, outs, hr, houts_len, houts_lt, hgates_valid, hgates_len, hAntiTable⟩ :=
    hAntiQ m hm_m1
  let L := n + s + r * (n + 2) + 3
  have hL_pos : 0 < L := Nat.succ_pos _
  obtain ⟨cCons, hcCons_valid, hcCons_len, hcCons_run⟩ := hConsCir L hL_pos
  let wFalse := 2 ^ n + gates.length
  let wTrue := 2 ^ n + gates.length + 1
  let base := 2 ^ n + gates.length + 2
  let gFalse : Gate := (fun _ _ => false, 0, 0)
  let gTrue : Gate := (fun _ _ => true, 0, 0)
  let inWires : List ℕ :=
    List.replicate n wTrue ++ [wFalse] ++ List.replicate s wTrue ++ [wFalse] ++
      chunkWires wTrue wFalse n r outs ++ [wFalse]
  have hinWires_len : inWires.length = L := by
    simp only [inWires, List.length_append, List.length_replicate, List.length_singleton,
      chunkWires_length wTrue wFalse n r outs houts_len, L]
    omega
  have hinWires_lt : ∀ o ∈ inWires, o < base := by
    intro o ho
    simp only [inWires, List.mem_append, List.mem_replicate, List.mem_singleton] at ho
    rcases ho with (((((⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩) | rfl) | hcw) | rfl)
    · dsimp only [wTrue, base]; omega
    · dsimp only [wFalse, base]; omega
    · dsimp only [wTrue, base]; omega
    · dsimp only [wFalse, base]; omega
    · rcases chunkWires_mem wTrue wFalse n r outs o hcw with rfl | rfl | hmem
      · dsimp only [wTrue, base]; omega
      · dsimp only [wFalse, base]; omega
      · exact Nat.lt_of_lt_of_le (houts_lt o hmem) (by dsimp only [base, n]; omega)
    · dsimp only [wFalse, base]; omega
  let remap : ℕ → ℕ := fun idx => if idx < L then inWires[idx]?.getD 0 else base + (idx - L)
  let remappedGates : List Gate := cCons.1.map fun g => (g.1, remap g.2.1, remap g.2.2)
  let compGates : List Gate := gates ++ [gFalse, gTrue] ++ remappedGates
  let compOut : ℕ := remap cCons.2
  have hcomp_len : compGates.length = gates.length + 2 + cCons.1.length := by
    simp only [compGates, remappedGates, List.length_append, List.length_cons, List.length_nil,
      List.length_map]
  refine ⟨(compGates, compOut), ?_, ?_, ?_⟩
  · -- Validity of composed circuit
    have hremap_lt : ∀ {idx j : ℕ}, idx < L + j → remap idx < base + j := by
      intro idx j hlt
      dsimp only [remap]
      split_ifs with h1
      · have h1' : idx < inWires.length := by omega
        rw [List.getElem?_eq_getElem h1']
        simp only [Option.getD_some]
        exact Nat.lt_of_lt_of_le (hinWires_lt _ (List.getElem_mem h1')) (Nat.le_add_right _ _)
      · omega
    refine ⟨?_, ?_⟩
    · rw [hcomp_len]
      have := hremap_lt hcCons_valid.1
      dsimp only [compOut, base, n] at this ⊢
      omega
    · intro i hi
      have hi' : i < gates.length + 2 + cCons.1.length := by rw [← hcomp_len]; exact hi
      have h2n_pos : 0 < 2 ^ (q * m) := Nat.two_pow_pos (q * m)
      by_cases hi1 : i < gates.length
      · have hget : compGates[i] = gates[i] := by
          simp only [compGates, List.append_assoc]
          rw [List.getElem_append_left hi1]
        rw [hget]
        exact hgates_valid i hi1
      · by_cases hi2 : i = gates.length
        · subst hi2
          have hget : compGates[gates.length] = gFalse := by
            simp only [compGates, List.append_assoc]
            rw [List.getElem_append_right le_rfl]
            simp
          rw [hget]
          exact ⟨by dsimp only [gFalse]; omega, by dsimp only [gFalse]; omega⟩
        · by_cases hi3 : i = gates.length + 1
          · subst hi3
            have hget : compGates[gates.length + 1] = gTrue := by
              simp only [compGates, List.append_assoc]
              rw [List.getElem_append_right (by omega : gates.length ≤ gates.length + 1)]
              have : gates.length + 1 - gates.length = 1 := by omega
              simp [this]
            rw [hget]
            exact ⟨by dsimp only [gTrue]; omega, by dsimp only [gTrue]; omega⟩
          · set j := i - (gates.length + 2)
            have hj : j < cCons.1.length := by omega
            have hget : compGates[i] = remappedGates[j]'(by simp [remappedGates]; exact hj) := by
              have hlen12 : (gates ++ [gFalse, gTrue]).length = gates.length + 2 := by simp
              have hge : (gates ++ [gFalse, gTrue]).length ≤ i := by omega
              rw [show compGates[i] = (remappedGates[i - (gates ++ [gFalse, gTrue]).length]'(by
                simp only [remappedGates, List.length_map]; omega))
                from List.getElem_append_right hge]
              congr 1
              omega
            rw [hget]
            simp only [remappedGates, List.getElem_map]
            have hv := hcCons_valid.2 j hj
            have h1 := hremap_lt hv.1
            have h2 := hremap_lt hv.2
            dsimp only [base, n] at h1 h2
            exact ⟨by omega, by omega⟩
  · -- Gate count bound: compGates.length ^ 10 ≤ 2 ^ (11 * n)
    have h2km_pos : 1 ≤ 2 ^ (k * m) := Nat.one_le_two_pow
    have hs_le : s ≤ 2 ^ (k * m) := by
      have h1 : s ≤ 2 ^ m := Nat.div_le_self _ _
      have h2 : 2 ^ m ≤ 2 ^ (k * m) := Nat.pow_le_pow_right (by decide) (by nlinarith)
      exact le_trans h1 h2
    have hL1_le : L + 1 ≤ 2 ^ ((k + 1) * m) := by
      have hlin : L + 1 ≤ (2 * q * m + 7) * 2 ^ (k * m) := by
        have h1 : n ≤ n * 2 ^ (k * m) := Nat.le_mul_of_pos_right n h2km_pos
        have h2 : r * (n + 2) ≤ 2 ^ (k * m) * (n + 2) := Nat.mul_le_mul_right _ hr
        have h3 : 4 ≤ 4 * 2 ^ (k * m) := Nat.le_mul_of_pos_right 4 h2km_pos
        have h4 : s ≤ 1 * 2 ^ (k * m) := by simpa using hs_le
        calc L + 1 = n + s + r * (n + 2) + 4 := rfl
          _ ≤ n * 2 ^ (k * m) + 1 * 2 ^ (k * m) + 2 ^ (k * m) * (n + 2) + 4 * 2 ^ (k * m) := by
              omega
          _ = (2 * q * m + 7) * 2 ^ (k * m) := by dsimp only [n]; ring
      have hcoef : 2 * q * m + 7 ≤ 2 ^ m := by
        have hsq : m * m ≤ 2 ^ m := sq_le_two_pow m hm_4
        have h7 : 7 ≤ 7 * m := by omega
        have hmul : (2 * q + 7) * m ≤ m * m := Nat.mul_le_mul_right m hm_q
        calc 2 * q * m + 7 ≤ 2 * q * m + 7 * m := by omega
          _ = (2 * q + 7) * m := by ring
          _ ≤ m * m := hmul
          _ ≤ 2 ^ m := hsq
      calc L + 1 ≤ (2 * q * m + 7) * 2 ^ (k * m) := hlin
        _ ≤ 2 ^ m * 2 ^ (k * m) := Nat.mul_le_mul_right _ hcoef
        _ = 2 ^ ((k + 1) * m) := by rw [← pow_add]; congr 1; ring
    have hCons_pow : 2 + cCons.1.length ≤ 2 ^ n * 2 ^ (k * m) := by
      have h1 : (L + 1) ^ d ≤ 2 ^ (d * (k + 1) * m) := by
        calc (L + 1) ^ d ≤ (2 ^ ((k + 1) * m)) ^ d := Nat.pow_le_pow_left hL1_le d
          _ = 2 ^ ((k + 1) * m * d) := (pow_mul 2 ((k + 1) * m) d).symm
          _ = 2 ^ (d * (k + 1) * m) := by congr 1; ring
      have hA2 : A + 2 ≤ 2 ^ (2 * m) := by
        have hlt : m < 2 ^ m := Nat.lt_two_pow_self
        have hle : 2 ^ m ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hexp : d * (k + 1) * m + 2 * m ≤ n := by
        have hqd : d * (k + 1) + 2 ≤ q := le_trans (le_max_right _ _) hq
        calc d * (k + 1) * m + 2 * m = (d * (k + 1) + 2) * m := by ring
          _ ≤ q * m := Nat.mul_le_mul_right m hqd
      have h2pow_pos : 1 ≤ 2 ^ (d * (k + 1) * m) := Nat.one_le_two_pow
      calc 2 + cCons.1.length ≤ 2 + A * (L + 1) ^ d := by omega
        _ ≤ 2 * 2 ^ (d * (k + 1) * m) + A * 2 ^ (d * (k + 1) * m) := by
            have := Nat.mul_le_mul_left A h1
            have := Nat.mul_le_mul_left 2 h2pow_pos
            omega
        _ = (A + 2) * 2 ^ (d * (k + 1) * m) := by ring
        _ ≤ 2 ^ (2 * m) * 2 ^ (d * (k + 1) * m) := Nat.mul_le_mul_right _ hA2
        _ = 2 ^ (d * (k + 1) * m + 2 * m) := by rw [← pow_add]; congr 1; ring
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hexp
        _ ≤ 2 ^ n * 2 ^ (k * m) := Nat.le_mul_of_pos_right _ h2km_pos
    have hcomp_le : compGates.length ≤ 2 ^ (n + k * m + 1) := by
      calc compGates.length = gates.length + (2 + cCons.1.length) := by omega
        _ ≤ 2 ^ n * 2 ^ (k * m) + 2 ^ n * 2 ^ (k * m) := Nat.add_le_add hgates_len hCons_pow
        _ = 2 ^ (n + k * m) * 2 := by rw [← pow_add]; ring
        _ = 2 ^ (n + k * m + 1) := by rw [pow_succ]
    have hexp10 : 10 * (n + k * m + 1) ≤ 11 * n := by
      have hqk : 10 * k + 10 ≤ q := le_trans (le_max_left _ _) hq
      have h10 : 10 * (k * m) + 10 ≤ n := by
        calc 10 * (k * m) + 10 ≤ 10 * (k * m) + 10 * m := by omega
          _ = (10 * k + 10) * m := by ring
          _ ≤ q * m := Nat.mul_le_mul_right m hqk
      omega
    calc compGates.length ^ 10 ≤ (2 ^ (n + k * m + 1)) ^ 10 := Nat.pow_le_pow_left hcomp_le 10
      _ = 2 ^ (10 * (n + k * m + 1)) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ (11 * n) := Nat.pow_le_pow_right (by decide) hexp10
  · -- Correctness on every truth table of length 2 ^ n
    intro table htable
    set wg := evalWires gates table
    have hwg_len : wg.length = 2 ^ n + gates.length := by
      simp [wg, evalWires_length, htable, n]
    set w0 := evalWires (gates ++ [gFalse, gTrue]) table
    have hw0_eq : w0 = wg ++ [false, true] := by
      simp [w0, wg, evalWires_append, evalWires, gFalse, gTrue]
    have hw0_len : w0.length = base := by
      simp [hw0_eq, hwg_len, base]
    have hw0_false : w0[wFalse]?.getD false = false := by
      rw [hw0_eq, show wFalse = wg.length from hwg_len.symm, List.getElem?_append_right le_rfl]
      simp
    have hw0_true : w0[wTrue]?.getD false = true := by
      rw [hw0_eq, show wTrue = wg.length + 1 from by dsimp only [wTrue]; omega,
        List.getElem?_append_right (by omega : wg.length ≤ wg.length + 1)]
      simp
    have hw0_old : ∀ o < 2 ^ n + gates.length, w0[o]?.getD false = wg[o]?.getD false := by
      intro o ho
      rw [hw0_eq, List.getElem?_append_left (by omega : o < wg.length)]
    set pairs := chunkBits n r (outs.map fun o => wg[o]?.getD false)
    have hpairs_len : ∀ p ∈ pairs, p.1.length = n := by
      refine chunkBits_mem_len n r _ ?_
      simp [houts_len, n]
    have hmap_outs : outs.map (fun o => w0[o]?.getD false) = outs.map (fun o => wg[o]?.getD false) := by
      refine List.map_congr_left fun o ho => hw0_old o (houts_lt o ho)
    set z := inWires.map (fun o => w0[o]?.getD false)
    have hz_eq : z = encConsist n s pairs := by
      simp only [z, inWires, List.map_append, List.map_replicate, List.map_singleton,
        hw0_true, hw0_false, encConsist, pairs]
      rw [chunkWires_map (fun o => w0[o]?.getD false) wTrue wFalse n hw0_true hw0_false r outs,
        hmap_outs]
    have hz_len : z.length = L := by simp [z, hinWires_len]
    have hrun_comp : (evalWires compGates table)[compOut]?.getD false = Lcons z := by
      have hcomp_eval : evalWires compGates table = evalWires remappedGates w0 :=
        evalWires_append (gates ++ [gFalse, gTrue]) remappedGates table
      rw [hcomp_eval]
      have hrm := evalWires_remap base L inWires w0 hw0_len hinWires_len hinWires_lt
        cCons.1 hcCons_valid.2 cCons.2 hcCons_valid.1
      have hcr : (evalWires cCons.1 z)[cCons.2]?.getD false = Lcons z := hcCons_run z hz_len
      simpa [remappedGates, compOut, remap, z] using hrm.trans hcr
    obtain ⟨hPairsCorrect, hAntiNo⟩ := hAntiTable table htable
    change ((∃ c, _ ∧ _ ∧ _) → (evalWires compGates table)[compOut]?.getD false = true) ∧
      ((¬ ∃ c, _ ∧ _ ∧ _) → (evalWires compGates table)[compOut]?.getD false = false)
    rw [hrun_comp]
    constructor
    · rintro ⟨c, hcValid, hcLen, hcTab⟩
      have hP : Pcons z := by
        refine ⟨n, s, pairs, hpairs_len, hz_eq, c, hcValid, hcLen, fun p hp => ?_⟩
        have hct : (evalWires c.1 p.1)[c.2]?.getD false =
            table[p.1.foldl (fun a b => 2 * a + cond b 1 0) 0]?.getD false :=
          hcTab p.1 (hpairs_len p hp)
        exact hct.trans (hPairsCorrect p hp).symm
      exact @decide_eq_true (Pcons z) (Classical.propDecidable _) hP
    · intro hHard
      have hNotP : ¬ Pcons z := by
        rintro ⟨n', s', pairs', hp', hz', c, hcValid, hcLen, hcMatch⟩
        have heq := encConsist_inj hpairs_len hp' (hz_eq.symm.trans hz')
        rcases heq with ⟨rfl, rfl, rfl⟩
        exact hAntiNo hHard ⟨c, hcValid, hcLen, hcMatch⟩
      exact @decide_eq_false (Pcons z) (Classical.propDecidable _) hNotP

end OMA.R_ComplexityTheory_P_ne_NP_R3_H2_R1
