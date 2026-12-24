import OMAReductions.R_wpc_berman_hartmanis_conjecture_R1

/-!
Recovering only the auxiliary string suffices. Put both inputs in that
string and prepend a unary block whose length is the decoder's output
bound at the combined input length. Any shorter codeword would force
the decoder to exceed that bound. We derive the bound directly from
the finite control and the time polynomial of the machine.
-/

namespace OMA.R_wpc_berman_hartmanis_conjecture_R1_H1_R1

open OMA.S_wpc_berman_hartmanis_conjecture Turing

/-- The auxiliary string is recoverable, with no requirement to recover
the original instance and no length condition. -/
def H1 : Prop :=
  ∀ L : Set Bits, NPComplete L →
    ∃ (f : Bits × Bits → Bits) (g : Bits → Bits),
      poly (fun p => framed p.1 ++ p.2) id f ∧ poly id id g ∧
      (∀ x y, g (f (x, y)) = y) ∧ (∀ x y, f (x, y) ∈ L ↔ x ∈ L)

/-- Preparing the pair with a polynomial-length unary header. -/
def H2 : Prop :=
  ∀ P : Polynomial ℕ,
    let enc := fun p : Bits × Bits => framed p.1 ++ p.2
    poly enc enc (fun p => (p.1, List.replicate (P.eval (p.1.length + p.2.length)) true ++
      false :: enc p))

/-- Strip the unary header and split at the framed field boundary. -/
def H3 : Prop :=
  poly id (fun p : Bits × Bits => framed p.1 ++ p.2)
    (fun z : Bits =>
      let s := (z.dropWhile id).tail
      let k := (s.takeWhile id).length
      let t := (s.dropWhile id).tail
      (t.take k, t.drop k))

/-- Composition with matching intermediate binary encodings. -/
def H4 : Prop :=
  ∀ (α β γ : Type) (a : α → Bits) (b : β → Bits) (c : γ → Bits)
    (f : α → β) (g : β → γ), poly a b f → poly b c g → poly a c (g ∘ f)

section

private lemma local_growth {K Λ σ : Type} [DecidableEq K] {Γ : K → Type}
    (q : TM2.Stmt Γ Λ σ) (k : K) :
    ∃ B : ℕ, ∀ v S, ((TM2.stepAux q v S).stk k).length ≤ (S k).length + B := by
  induction q with
  | halt => exact ⟨0, fun _ _ => le_rfl⟩
  | goto _ => exact ⟨0, fun _ _ => le_rfl⟩
  | load f _ ih =>
    obtain ⟨B, h⟩ := ih
    exact ⟨B, fun v S => h (f v) S⟩
  | peek i f _ ih =>
    obtain ⟨B, h⟩ := ih
    exact ⟨B, fun v S => h (f v (S i).head?) S⟩
  | branch p _ _ hl hr =>
    obtain ⟨a, ha⟩ := hl
    obtain ⟨b, hb⟩ := hr
    refine ⟨max a b, fun v S => ?_⟩
    simp only [TM2.stepAux]
    cases p v
    · exact (hb v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ha v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | push i f _ ih =>
    obtain ⟨B, h⟩ := ih
    refine ⟨B+1, fun v S => (h v (Function.update S i (f v :: S i))).trans ?_⟩
    by_cases e : k = i
    · subst k
      simp only [Function.update_self, List.length_cons]
      omega
    · rw [Function.update_of_ne e]
      omega
  | pop i f _ ih =>
    obtain ⟨B, h⟩ := ih
    refine ⟨B, fun v S => (h (f v (S i).head?) (Function.update S i (S i).tail)).trans ?_⟩
    by_cases e : k = i
    · subst k
      simp
    · rw [Function.update_of_ne e]

private lemma output_bound (g : Bits → Bits) (hg : poly id id g) :
    ∃ P : Polynomial ℕ, ∀ (w : Bits) (n : ℕ), w.length ≤ n → (g w).length ≤ P.eval n := by
  obtain ⟨M⟩ := hg
  let m := M.tm
  let _ : Fintype m.Λ := m.ΛFin
  choose cost hcost using fun l : m.Λ => local_growth (m.m l) m.k₁
  let B := Finset.univ.sup cost
  have run_bound (s : ℕ) (c d : m.Cfg)
      (he : (flip bind m.step)^[s] (some c) = some d) :
      (d.stk m.k₁).length ≤ (c.stk m.k₁).length + s * B := by
    induction s generalizing c with
    | zero =>
      change some c = some d at he
      simp [Option.some.inj he]
    | succ s ih =>
      rw [Function.iterate_succ_apply] at he
      rcases c with ⟨_ | l, v, S⟩
      · have hz : (flip bind m.step)^[s] none = none :=
          Function.iterate_fixed (f := flip bind m.step) (x := none) rfl s
        change (flip bind m.step)^[s] none = some d at he
        rw [hz] at he
        contradiction
      · have hr := ih (TM2.stepAux (m.m l) v S) he
        have hc := hcost l v S
        have hl : cost l ≤ B := Finset.le_sup (f := cost) (Finset.mem_univ l)
        dsimp only
        rw [Nat.succ_mul]
        omega
  refine ⟨Polynomial.X + M.time * Polynomial.C B, ?_⟩
  intro w n hw
  have hm : M.time.eval w.length ≤ M.time.eval n := by
    rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
    exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw i)
  let r := M.outputsFun w
  have ht : r.steps * B ≤ M.time.eval n * B :=
    Nat.mul_le_mul_right _ (r.steps_le_m.trans hm)
  have hi (k : m.K) (xs : List (m.Γ m.k₀)) : ((initList m xs).stk k).length ≤ xs.length := by
    by_cases e : k = m.k₀
    · subst k
      simp [initList]
    · simp [initList, e]
  have ho (ys : List (m.Γ m.k₁)) : (haltList m ys).stk m.k₁ = ys := by simp [haltList]
  have hh := run_bound r.steps (initList m (w.map M.inputAlphabet.invFun))
    (haltList m ((g w).map M.outputAlphabet.invFun)) r.evals_in_steps
  rw [ho, List.length_map] at hh
  have h0 := hi m.k₁ (w.map M.inputAlphabet.invFun)
  rw [List.length_map] at h0
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
  omega

end

theorem main : H1 → H2 → H3 → H4 → OMA.R_wpc_berman_hartmanis_conjecture_R1.H1 := by
  intro weak prepare parse comp L hL
  obtain ⟨f, g, hf, hg, recover, preserve⟩ := weak L hL
  obtain ⟨P, bound⟩ := output_bound g hg
  let enc (p : Bits × Bits) := framed p.1 ++ p.2
  let pack (p : Bits × Bits) : Bits × Bits :=
    (p.1, List.replicate (P.eval (p.1.length + p.2.length)) true ++ false :: enc p)
  let unpack (z : Bits) : Bits × Bits :=
    let s := (z.dropWhile id).tail
    let k := (s.takeWhile id).length
    let t := (s.dropWhile id).tail
    (t.take k, t.drop k)
  refine ⟨f ∘ pack, unpack ∘ g, comp _ _ _ enc enc id pack f (prepare P) hf,
    comp _ _ _ id id enc g unpack hg parse, ?_, ?_, ?_⟩
  · intro x y
    change unpack (g (f (x, (pack (x, y)).2))) = (x, y)
    rw [recover]
    simp [unpack, pack, enc, framed, List.append_assoc]
  · intro x y
    exact preserve x (pack (x, y)).2
  · intro x y
    by_contra! h
    have he := bound (f (x, (pack (x, y)).2)) (x.length + y.length) h
    rw [recover] at he
    simp only [pack, List.length_append, List.length_replicate, List.length_cons] at he
    omega

end OMA.R_wpc_berman_hartmanis_conjecture_R1_H1_R1
