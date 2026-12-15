import OMAStatements.S_mo_486328

/-!
# Reduction mo-486328.R1 of Is the equational theory of (ℕ, +, ×, factorial, 0, 1) decidable?

Credit: @deetilya

We define a canonical polynomial-and-factorial normal form using sorted multisets of atoms
(encoded variables `2 * i` and normalized nonzero constant-free factorials `2 * encPoly p + 1`),
prove soundness with respect to `Term.eval`, and prove primitive recursiveness / computability
(`ComputablePred`) of normalized RPN parsing and equality.

The remaining problem is cleanly reduced to two mathematical completeness claims:
* `H1`: Univariate completeness (semantically equal 1-variable terms have identical normal forms).
* `H2`: Multivariate-to-univariate specialization (distinct normal forms remain distinct under
  some substitution into the single variable `var 0`).
-/

namespace OMA.R_mo_486328_R1

open OMA.S_mo_486328

def H1 : Prop :=
  let L := List ℕ
  let T := ℕ × L
  let P := List T
  let encL : L → ℕ := List.rec (motive := fun _ : L => ℕ) 0 fun a _ r => Nat.pair a r + 1
  let encP : P → ℕ :=
    List.rec (motive := fun _ : P => ℕ) 0 fun t _ r => Nat.pair (Nat.pair t.1 (encL t.2)) r + 1
  let insM (a : ℕ) : L → L :=
    List.rec (motive := fun _ : L => L) [a] fun b l ih => if a ≤ b then a :: b :: l else b :: ih
  let mrgM (m₁ m₂ : L) : L := m₁.foldl (fun acc a => insM a acc) m₂
  let insT (t : T) (p : P) : P :=
    @ite P (t.1 = 0) (Nat.decEq t.1 0) p
      (@List.rec T (fun _ => P) [t]
        (fun (b : T) (l ih : P) =>
          @ite P (encL t.2 = encL b.2) (Nat.decEq (encL t.2) (encL b.2)) ((t.1 + b.1, b.2) :: l)
            (@ite P (encL t.2 ≤ encL b.2) (Nat.decLe (encL t.2) (encL b.2)) (t :: b :: l) (b :: ih))) p)
  let addP (p₁ p₂ : P) : P := p₁.foldl (fun acc t => insT t acc) p₂
  let mulMP (t : T) (p : P) : P := p.foldl (fun acc b => insT (t.1 * b.1, mrgM t.2 b.2) acc) []
  let mulP (p₁ p₂ : P) : P := p₁.foldl (fun acc t => addP acc (mulMP t p₂)) []
  let factP (p : P) : P :=
    let c := (p.filter fun t => t.2.isEmpty).foldl (fun acc t => acc + t.1) 0
    let r := p.filter fun t => !t.2.isEmpty
    List.casesOn (motive := fun _ : P => P) r [(c.factorial, [])] fun _ _ =>
      Nat.rec [(1, [2 * encP r + 1])] (fun k acc => mulP (insT (k + 1, []) r) acc) c
  let normT : Term → P :=
    Term.rec [] [(1, [])] (fun i => [(1, [2 * i])]) (fun _ _ => addP) (fun _ _ => mulP) fun _ => factP
  let ovz : Term → Prop :=
    Term.rec True True (fun i => i = 0) (fun _ _ a b => a ∧ b) (fun _ _ a b => a ∧ b) fun _ a => a
  ∀ t₁ t₂ : Term, ovz t₁ → ovz t₂ →
    (∀ n : ℕ, t₁.eval (fun _ => n) = t₂.eval (fun _ => n)) → normT t₁ = normT t₂

def H2 : Prop :=
  let L := List ℕ
  let T := ℕ × L
  let P := List T
  let encL : L → ℕ := List.rec (motive := fun _ : L => ℕ) 0 fun a _ r => Nat.pair a r + 1
  let encP : P → ℕ :=
    List.rec (motive := fun _ : P => ℕ) 0 fun t _ r => Nat.pair (Nat.pair t.1 (encL t.2)) r + 1
  let insM (a : ℕ) : L → L :=
    List.rec (motive := fun _ : L => L) [a] fun b l ih => if a ≤ b then a :: b :: l else b :: ih
  let mrgM (m₁ m₂ : L) : L := m₁.foldl (fun acc a => insM a acc) m₂
  let insT (t : T) (p : P) : P :=
    @ite P (t.1 = 0) (Nat.decEq t.1 0) p
      (@List.rec T (fun _ => P) [t]
        (fun (b : T) (l ih : P) =>
          @ite P (encL t.2 = encL b.2) (Nat.decEq (encL t.2) (encL b.2)) ((t.1 + b.1, b.2) :: l)
            (@ite P (encL t.2 ≤ encL b.2) (Nat.decLe (encL t.2) (encL b.2)) (t :: b :: l) (b :: ih))) p)
  let addP (p₁ p₂ : P) : P := p₁.foldl (fun acc t => insT t acc) p₂
  let mulMP (t : T) (p : P) : P := p.foldl (fun acc b => insT (t.1 * b.1, mrgM t.2 b.2) acc) []
  let mulP (p₁ p₂ : P) : P := p₁.foldl (fun acc t => addP acc (mulMP t p₂)) []
  let factP (p : P) : P :=
    let c := (p.filter fun t => t.2.isEmpty).foldl (fun acc t => acc + t.1) 0
    let r := p.filter fun t => !t.2.isEmpty
    List.casesOn (motive := fun _ : P => P) r [(c.factorial, [])] fun _ _ =>
      Nat.rec [(1, [2 * encP r + 1])] (fun k acc => mulP (insT (k + 1, []) r) acc) c
  let normT : Term → P :=
    Term.rec [] [(1, [])] (fun i => [(1, [2 * i])]) (fun _ _ => addP) (fun _ _ => mulP) fun _ => factP
  let ovz : Term → Prop :=
    Term.rec True True (fun i => i = 0) (fun _ _ a b => a ∧ b) (fun _ _ a b => a ∧ b) fun _ a => a
  let subst (s : ℕ → Term) : Term → Term :=
    Term.rec .zero .one s (fun _ _ => .add) (fun _ _ => .mul) fun _ => .factorial
  ∀ t₁ t₂ : Term, normT t₁ ≠ normT t₂ →
    ∃ s : ℕ → Term, (∀ i, ovz (s i)) ∧ normT (subst s t₁) ≠ normT (subst s t₂)

theorem main : H1 → H2 → type_of% @OMA.S_mo_486328.main := by
  intro h1 h2
  let encListNat : List ℕ → ℕ :=
    List.rec 0 fun a _ r => Nat.pair a r + 1
  let encPoly : List (ℕ × List ℕ) → ℕ :=
    List.rec 0 fun t _ r => Nat.pair (Nat.pair t.1 (encListNat t.2)) r + 1
  have encListNat_inj : Function.Injective encListNat := by
    intro l₁ l₂ h
    induction l₁ generalizing l₂ with
    | nil =>
      cases l₂ with
      | nil => rfl
      | cons _ _ => simp [encListNat] at h
    | cons a l₁ ih =>
      cases l₂ with
      | nil => simp [encListNat] at h
      | cons b l₂ =>
        simp only [encListNat, Nat.add_right_cancel_iff, Nat.pair_eq_pair] at h
        rw [h.1, ih h.2]
  have mem_encListNat_lt : ∀ {x : ℕ} {l : List ℕ}, x ∈ l → x < encListNat l := by
    intro x l hx
    induction l with
    | nil => cases hx
    | cons a l ih =>
      rcases List.mem_cons.1 hx with rfl | hx
      · exact Nat.lt_succ_of_le (Nat.left_le_pair x (encListNat l))
      · exact Nat.lt_succ_of_le (le_trans (Nat.le_of_lt (ih hx)) (Nat.right_le_pair a (encListNat l)))
  let decListNat : ℕ → List ℕ := fun n =>
    Nat.strongRecOn (motive := fun _ => List ℕ) n fun m rec =>
      match m with
      | 0 => []
      | k + 1 =>
        k.unpair.1 :: rec k.unpair.2 (Nat.lt_succ_of_le (Nat.unpair_right_le k))
  let decPoly : ℕ → List (ℕ × List ℕ) := fun n =>
    Nat.strongRecOn (motive := fun _ => List (ℕ × List ℕ)) n fun m rec =>
      match m with
      | 0 => []
      | k + 1 =>
        ((k.unpair.1).unpair.1, decListNat (k.unpair.1).unpair.2) ::
          rec k.unpair.2 (Nat.lt_succ_of_le (Nat.unpair_right_le k))
  have decListNat_zero : decListNat 0 = [] := by
    dsimp only [decListNat]
    rw [Nat.strongRecOn_eq]
  have decListNat_succ : ∀ k : ℕ, decListNat (k + 1) = k.unpair.1 :: decListNat k.unpair.2 := by
    intro k
    dsimp only [decListNat]
    rw [Nat.strongRecOn_eq]
  have decPoly_zero : decPoly 0 = [] := by
    dsimp only [decPoly]
    rw [Nat.strongRecOn_eq]
  have decPoly_succ : ∀ k : ℕ,
      decPoly (k + 1) = ((k.unpair.1).unpair.1, decListNat (k.unpair.1).unpair.2) :: decPoly k.unpair.2 := by
    intro k
    dsimp only [decPoly]
    rw [Nat.strongRecOn_eq]
  have decListNat_encListNat : ∀ l : List ℕ, decListNat (encListNat l) = l := by
    intro l
    induction l with
    | nil => exact decListNat_zero
    | cons a l ih =>
      simp only [encListNat, decListNat_succ, Nat.unpair_pair, ih]
  have decPoly_encPoly : ∀ p : List (ℕ × List ℕ), decPoly (encPoly p) = p := by
    intro p
    induction p with
    | nil => exact decPoly_zero
    | cons hd tl ih =>
      rcases hd with ⟨c, m⟩
      simp only [encPoly, decPoly_succ, Nat.unpair_pair, decListNat_encListNat, ih]
  have mem_decListNat_lt : ∀ {n x : ℕ}, x ∈ decListNat n → x < n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hx
      cases n with
      | zero => rw [decListNat_zero] at hx; cases hx
      | succ k =>
        rw [decListNat_succ] at hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact Nat.lt_succ_of_le (Nat.unpair_left_le k)
        · have hlt : k.unpair.2 < k + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le k)
          exact lt_trans (ih _ hlt hx) hlt
  have mem_decPoly_lt : ∀ {n c : ℕ} {m : List ℕ}, (c, m) ∈ decPoly n →
      ∀ {x : ℕ}, x ∈ m → x < n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro c m hm x hx
      cases n with
      | zero => rw [decPoly_zero] at hm; cases hm
      | succ k =>
        rw [decPoly_succ] at hm
        rcases List.mem_cons.1 hm with h0 | hm
        · cases h0
          have hx1 : x < (k.unpair.1).unpair.2 := mem_decListNat_lt hx
          have hx2 : (k.unpair.1).unpair.2 ≤ k.unpair.1 := Nat.unpair_right_le _
          have hx3 : k.unpair.1 ≤ k := Nat.unpair_left_le k
          exact Nat.lt_succ_of_le (le_trans (Nat.le_of_lt hx1) (le_trans hx2 hx3))
        · have hlt : k.unpair.2 < k + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le k)
          exact lt_trans (ih _ hlt hm hx) hlt
  let evalAtom (env : ℕ → ℕ) : ℕ → ℕ := fun a =>
    Nat.strongRecOn (motive := fun _ => ℕ) a fun n rec =>
      if hn : n % 2 = 0 then env (n / 2)
      else
        let q := (n - 1) / 2
        (((decPoly q).attach.map fun (xt : {t : ℕ × List ℕ // t ∈ decPoly q}) =>
          xt.1.1 * (xt.1.2.attach.map fun (xx : {x : ℕ // x ∈ xt.1.2}) =>
            rec xx.1 (lt_trans (mem_decPoly_lt xt.2 xx.2) (by omega))).prod).sum).factorial
  let evalMonom (env : ℕ → ℕ) (m : List ℕ) : ℕ :=
    (m.map (evalAtom env)).prod
  let evalPoly (env : ℕ → ℕ) (p : List (ℕ × List ℕ)) : ℕ :=
    (p.map fun t => t.1 * evalMonom env t.2).sum
  have evalAtom_even : ∀ (env : ℕ → ℕ) (i : ℕ), evalAtom env (2 * i) = env i := by
    intro env i
    dsimp only [evalAtom]
    rw [Nat.strongRecOn_eq]
    have h : (2 * i) % 2 = 0 := by omega
    simp [h]
  have evalAtom_odd : ∀ (env : ℕ → ℕ) (p : List (ℕ × List ℕ)),
      evalAtom env (2 * encPoly p + 1) = (evalPoly env p).factorial := by
    intro env p
    have hattach : ∀ {α β : Type} (l : List α) (f : {x : α // x ∈ l} → β) (g : α → β),
        (∀ x : {x : α // x ∈ l}, f x = g x.1) → l.attach.map f = l.map g := by
      intro α β l f g hfg
      have hf : f = g ∘ Subtype.val := funext hfg
      rw [hf, ← List.map_map, List.attach_map_subtype_val]
    dsimp only [evalAtom]
    rw [Nat.strongRecOn_eq]
    have h1 : ¬ ((2 * encPoly p + 1) % 2 = 0) := by omega
    simp only [h1, ↓reduceDIte]
    congr 1
    rw [hattach (decPoly ((2 * encPoly p + 1 - 1) / 2)) _
      (fun t => t.1 * evalMonom env t.2) fun xt => ?_]
    · rw [show (2 * encPoly p + 1 - 1) / 2 = encPoly p by omega, decPoly_encPoly]
    · congr 1
      simp only [evalMonom]
      congr 1
      exact hattach xt.1.2 _ (evalAtom env) fun _ => rfl
  let insertMonom (a : ℕ) (m : List ℕ) : List ℕ :=
    List.rec (motive := fun _ : List ℕ => List ℕ) [a] (fun b l ih => if a ≤ b then a :: b :: l else b :: ih) m
  let mergeMonom (m₁ m₂ : List ℕ) : List ℕ :=
    m₁.foldl (fun acc a => insertMonom a acc) m₂
  let insertTerm (t : ℕ × List ℕ) (p : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
    @ite (List (ℕ × List ℕ)) (t.1 = 0) (Nat.decEq t.1 0) p
      (@List.rec (ℕ × List ℕ) (fun _ => List (ℕ × List ℕ)) [t]
        (fun (b : ℕ × List ℕ) (l ih : List (ℕ × List ℕ)) =>
          @ite (List (ℕ × List ℕ)) (encListNat t.2 = encListNat b.2) (Nat.decEq (encListNat t.2) (encListNat b.2))
            ((t.1 + b.1, b.2) :: l)
            (@ite (List (ℕ × List ℕ)) (encListNat t.2 ≤ encListNat b.2) (Nat.decLe (encListNat t.2) (encListNat b.2))
              (t :: b :: l) (b :: ih))) p)
  let addPoly (p₁ p₂ : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
    p₁.foldl (fun acc t => insertTerm t acc) p₂
  let mulMonomPoly (t : ℕ × List ℕ) (p : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
    p.foldl (fun acc b => insertTerm (t.1 * b.1, mergeMonom t.2 b.2) acc) []
  let mulPoly (p₁ p₂ : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
    p₁.foldl (fun acc t => addPoly acc (mulMonomPoly t p₂)) []
  let factPoly (p : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
    let constSum := (p.filter fun t => t.2.isEmpty).foldl (fun acc t => acc + t.1) 0
    let rest := p.filter fun t => !t.2.isEmpty
    List.casesOn (motive := fun _ : List (ℕ × List ℕ) => List (ℕ × List ℕ)) rest
      [(constSum.factorial, [])] fun _ _ =>
      Nat.rec [(1, [2 * encPoly rest + 1])]
        (fun k acc => mulPoly (insertTerm (k + 1, []) rest) acc) constSum
  let normTerm : Term → List (ℕ × List ℕ) :=
    Term.rec [] [(1, [])] (fun i => [(1, [2 * i])]) (fun _ _ => addPoly) (fun _ _ => mulPoly)
      (fun _ => factPoly)
  have evalMonom_insert : ∀ (env : ℕ → ℕ) (a : ℕ) (m : List ℕ),
      evalMonom env (insertMonom a m) = evalAtom env a * evalMonom env m := by
    intro env a m
    induction m with
    | nil => simp [insertMonom, evalMonom]
    | cons b l ih =>
      simp only [insertMonom]
      split_ifs
      · simp [evalMonom]
      · simp only [evalMonom, List.map_cons, List.prod_cons] at ih ⊢
        rw [ih]; ring
  have evalMonom_merge : ∀ (env : ℕ → ℕ) (m₁ m₂ : List ℕ),
      evalMonom env (mergeMonom m₁ m₂) = evalMonom env m₁ * evalMonom env m₂ := by
    intro env m₁ m₂
    dsimp only [mergeMonom]
    induction m₁ generalizing m₂ with
    | nil => simp [evalMonom]
    | cons a l ih =>
      simp only [List.foldl_cons, ih, evalMonom_insert, evalMonom, List.map_cons, List.prod_cons]
      ring
  have ite_pos' : ∀ {α : Type} {c : Prop} {d : Decidable c} {a b : α},
      c → @ite α c d a b = a := by
    intro α c d a b h
    cases d with
    | isFalse h' => exact absurd h h'
    | isTrue _ => rfl
  have ite_neg' : ∀ {α : Type} {c : Prop} {d : Decidable c} {a b : α},
      ¬ c → @ite α c d a b = b := by
    intro α c d a b h
    cases d with
    | isFalse _ => rfl
    | isTrue h' => exact absurd h' h
  have evalPoly_cons : ∀ (env : ℕ → ℕ) (t : ℕ × List ℕ) (p : List (ℕ × List ℕ)),
      evalPoly env (t :: p) = t.1 * evalMonom env t.2 + evalPoly env p := fun _ _ _ => rfl
  have evalPoly_insertTerm : ∀ (env : ℕ → ℕ) (t : ℕ × List ℕ) (p : List (ℕ × List ℕ)),
      evalPoly env (insertTerm t p) = t.1 * evalMonom env t.2 + evalPoly env p := by
    intro env t p
    rcases t with ⟨c, m⟩
    rcases eq_or_ne c 0 with rfl | hc
    · dsimp only [insertTerm]
      rw [ite_pos' rfl]
      simp [evalPoly]
    · dsimp only [insertTerm]
      rw [ite_neg' hc]
      induction p with
      | nil => simp [evalPoly]
      | cons b l ih =>
        rcases b with ⟨c', m'⟩
        dsimp only
        rcases eq_or_ne (encListNat m) (encListNat m') with heq | heq
        · rw [ite_pos' heq]
          have hm : m = m' := encListNat_inj heq
          subst hm
          simp only [evalPoly, List.map_cons, List.sum_cons]
          ring
        · rw [ite_neg' heq]
          rcases Nat.lt_or_ge (encListNat m') (encListNat m) with hlt | hle
          · have hle : ¬ (encListNat m ≤ encListNat m') := Nat.not_le_of_gt hlt
            rw [ite_neg' hle, evalPoly_cons, evalPoly_cons, ih]
            dsimp only
            ring
          · rw [ite_pos' hle]
            simp only [evalPoly, List.map_cons, List.sum_cons]
  have evalPoly_addPoly : ∀ (env : ℕ → ℕ) (p₁ p₂ : List (ℕ × List ℕ)),
      evalPoly env (addPoly p₁ p₂) = evalPoly env p₁ + evalPoly env p₂ := by
    intro env p₁ p₂
    dsimp only [addPoly]
    induction p₁ generalizing p₂ with
    | nil => simp [evalPoly]
    | cons t tl ih =>
      simp only [List.foldl_cons, ih, evalPoly_insertTerm, evalPoly, List.map_cons, List.sum_cons]
      ring
  have evalPoly_mulMonomPoly : ∀ (env : ℕ → ℕ) (t : ℕ × List ℕ) (p : List (ℕ × List ℕ)),
      evalPoly env (mulMonomPoly t p) = t.1 * evalMonom env t.2 * evalPoly env p := by
    intro env t p
    dsimp only [mulMonomPoly]
    have hgen : ∀ (acc q : List (ℕ × List ℕ)),
        evalPoly env (q.foldl (fun a b => insertTerm (t.1 * b.1, mergeMonom t.2 b.2) a) acc) =
          evalPoly env acc + t.1 * evalMonom env t.2 * evalPoly env q := by
      intro acc q
      induction q generalizing acc with
      | nil => simp [evalPoly]
      | cons b l ih =>
        simp only [List.foldl_cons, ih, evalPoly_insertTerm, evalMonom_merge, evalPoly,
          List.map_cons, List.sum_cons]
        ring
    simpa [evalPoly] using hgen [] p
  have evalPoly_mulPoly : ∀ (env : ℕ → ℕ) (p₁ p₂ : List (ℕ × List ℕ)),
      evalPoly env (mulPoly p₁ p₂) = evalPoly env p₁ * evalPoly env p₂ := by
    intro env p₁ p₂
    dsimp only [mulPoly]
    have hgen : ∀ (acc q : List (ℕ × List ℕ)),
        evalPoly env (q.foldl (fun a t => addPoly a (mulMonomPoly t p₂)) acc) =
          evalPoly env acc + evalPoly env q * evalPoly env p₂ := by
      intro acc q
      induction q generalizing acc with
      | nil => simp [evalPoly]
      | cons t tl ih =>
        simp only [List.foldl_cons, ih, evalPoly_addPoly, evalPoly_mulMonomPoly, evalPoly,
          List.map_cons, List.sum_cons]
        ring
    simpa [evalPoly] using hgen [] p₁
  have evalPoly_split_empty : ∀ (env : ℕ → ℕ) (p : List (ℕ × List ℕ)),
      evalPoly env p =
        (p.filter fun t => t.2.isEmpty).foldl (fun acc t => acc + t.1) 0 +
        evalPoly env (p.filter fun t => !t.2.isEmpty) := by
    intro env p
    have hfold : ∀ (l : List (ℕ × List ℕ)) (acc : ℕ),
        l.foldl (fun s t => s + t.1) acc = acc + (l.map fun t => t.1).sum := by
      intro l acc
      induction l generalizing acc with
      | nil => simp
      | cons t tl ih =>
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
        ring
    rw [hfold, zero_add]
    induction p with
    | nil => simp [evalPoly]
    | cons t tl ih =>
      rcases t with ⟨c, m⟩
      cases m with
      | nil =>
        simp only [List.filter_cons, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          List.map_cons, List.sum_cons, evalPoly, evalMonom, List.map_nil, List.prod_nil, mul_one] at ih ⊢
        rw [ih]; ring
      | cons a l =>
        simp only [List.filter_cons, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          Bool.not_false, evalPoly, List.map_cons, List.sum_cons] at ih ⊢
        rw [ih]; ring
  have evalPoly_factPoly : ∀ (env : ℕ → ℕ) (p : List (ℕ × List ℕ)),
      evalPoly env (factPoly p) = (evalPoly env p).factorial := by
    intro env p
    rw [evalPoly_split_empty env p]
    dsimp only [factPoly]
    set constSum := (p.filter fun t => t.2.isEmpty).foldl (fun acc t => acc + t.1) 0
    set rest := p.filter fun t => !t.2.isEmpty
    cases hrest : rest with
    | nil =>
      simp [evalPoly, evalMonom]
    | cons hd tl =>
      have heq : ∀ n : ℕ,
          evalPoly env (Nat.rec [(1, [2 * encPoly rest + 1])]
            (fun k acc => mulPoly (insertTerm (k + 1, []) rest) acc) n) =
            (n + evalPoly env rest).factorial := by
        intro n
        induction n with
        | zero =>
          change evalPoly env [(1, [2 * encPoly rest + 1])] = (0 + evalPoly env rest).factorial
          simp only [zero_add, evalPoly, evalMonom, List.map_cons, List.map_nil, List.prod_cons,
            List.prod_nil, mul_one, one_mul, List.sum_cons, List.sum_nil, add_zero]
          exact evalAtom_odd env rest
        | succ k ih =>
          dsimp only
          rw [evalPoly_mulPoly, evalPoly_insertTerm]
          simp only [evalMonom, List.map_nil, List.prod_nil, mul_one]
          rw [ih, show k + 1 + evalPoly env rest = (k + evalPoly env rest) + 1 by omega,
            Nat.factorial_succ]
      simpa [hrest] using heq constSum
  have evalPoly_normTerm : ∀ (env : ℕ → ℕ) (t : Term),
      evalPoly env (normTerm t) = t.eval env := by
    intro env t
    induction t with
    | zero => simp [normTerm, evalPoly, Term.eval]
    | one => simp [normTerm, evalPoly, evalMonom, Term.eval]
    | var i => simp [normTerm, evalPoly, evalMonom, evalAtom_even, Term.eval]
    | add l r ihl ihr => simp [normTerm, evalPoly_addPoly, ihl, ihr, Term.eval]
    | mul l r ihl ihr => simp [normTerm, evalPoly_mulPoly, ihl, ihr, Term.eval]
    | factorial arg ih => simp [normTerm, evalPoly_factPoly, ih, Term.eval]
  let readTokenPoly (stack : List (List (ℕ × List ℕ))) (token : ℕ) :
      Option (List (List (ℕ × List ℕ))) :=
    match token with
    | 0 => some ([] :: stack)
    | 1 => some ([(1, [])] :: stack)
    | 2 =>
      match stack with
      | right :: left :: rest => some (addPoly left right :: rest)
      | _ => none
    | 3 =>
      match stack with
      | right :: left :: rest => some (mulPoly left right :: rest)
      | _ => none
    | 4 =>
      match stack with
      | arg :: rest => some (factPoly arg :: rest)
      | _ => none
    | i + 5 => some ([(1, [2 * i])] :: stack)
  let parseNorm (tokens : List ℕ) : Option (List (ℕ × List ℕ)) :=
    match tokens.foldl (fun o tok => o.bind fun st => readTokenPoly st tok) (some []) with
    | some [p] => some p
    | _ => none
  have readTokenPoly_map : ∀ (st : List Term) (tok : ℕ),
      readTokenPoly (st.map normTerm) tok = (readToken st tok).map (List.map normTerm) := by
    intro st tok
    rcases tok with _ | _ | _ | _ | _ | i
    · rfl
    · rfl
    · rcases st with _ | ⟨r, _ | ⟨l, rest⟩⟩ <;> rfl
    · rcases st with _ | ⟨r, _ | ⟨l, rest⟩⟩ <;> rfl
    · rcases st with _ | ⟨arg, rest⟩ <;> rfl
    · rfl
  have foldl_readTokenPoly_eq : ∀ (tokens : List ℕ) (st : List Term),
      tokens.foldl (fun o tok => o.bind fun s => readTokenPoly s tok) (some (st.map normTerm)) =
        (tokens.foldlM readToken st).map (List.map normTerm) := by
    intro tokens st
    induction tokens generalizing st with
    | nil => rfl
    | cons tok toks ih =>
      simp only [List.foldl_cons, Option.bind_some, List.foldlM_cons, readTokenPoly_map]
      cases h : readToken st tok with
      | none =>
        simp only [Option.map_none]
        clear ih
        induction toks with
        | nil => rfl
        | cons _ _ hrest => simpa [List.foldl_cons] using hrest
      | some st' =>
        simpa [Option.map_some] using ih st'
  have parseNorm_eq : ∀ tokens : List ℕ, parseNorm tokens = (parse tokens).map normTerm := by
    intro tokens
    dsimp only [parseNorm, parse]
    have h := foldl_readTokenPoly_eq tokens []
    simp only [List.map_nil] at h
    rw [h]
    rcases tokens.foldlM readToken [] with _ | st
    · rfl
    · rcases st with _ | ⟨t, _ | _⟩ <;> rfl
  have primrec_encListNat : Primrec encListNat := by
    have hstep : Primrec₂ fun (_ : List ℕ) (x : ℕ × List ℕ × ℕ) => Nat.pair x.1 x.2.2 + 1 :=
      (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).to₂
    refine (Primrec.list_rec .id (Primrec.const 0) hstep).of_eq fun l => ?_
    induction l with
    | nil => rfl
    | cons a l ih => simp [encListNat]
  have primrec_encPoly : Primrec encPoly := by
    have hstep : Primrec₂ fun (_ : List (ℕ × List ℕ))
        (x : (ℕ × List ℕ) × List (ℕ × List ℕ) × ℕ) =>
        Nat.pair (Nat.pair x.1.1 (encListNat x.1.2)) x.2.2 + 1 :=
      (Primrec.succ.comp (Primrec₂.natPair.comp
        (Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
          (primrec_encListNat.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).to₂
    refine (Primrec.list_rec .id (Primrec.const 0) hstep).of_eq fun p => ?_
    induction p with
    | nil => rfl
    | cons t p ih => rcases t with ⟨c, m⟩; simp [encPoly]
  have primrec_insertMonom : Primrec₂ insertMonom := by
    have hstep : Primrec₂ fun (am : ℕ × List ℕ) (x : ℕ × List ℕ × List ℕ) =>
        if am.1 ≤ x.1 then am.1 :: x.1 :: x.2.1 else x.1 :: x.2.2 :=
      (Primrec.ite
        (Primrec.nat_le.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.fst)
          (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
            (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).to₂
    refine (Primrec.list_rec Primrec.snd
      (Primrec.list_cons.comp Primrec.fst (Primrec.const [])) hstep).of_eq fun ⟨a, m⟩ => ?_
    induction m <;> rfl
  have primrec_mergeMonom : Primrec₂ mergeMonom :=
    Primrec.list_foldl Primrec.fst Primrec.snd
      (primrec_insertMonom.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)).to₂
  have primrec_insertTerm : Primrec₂ insertTerm := by
    let Z := ((ℕ × List ℕ) × List (ℕ × List ℕ)) ×
      ((ℕ × List ℕ) × List (ℕ × List ℕ) × List (ℕ × List ℕ))
    have hstep :=
      (@Primrec.ite Z (List (ℕ × List ℕ)) _ _
        (fun z : Z => encListNat z.1.1.2 = encListNat z.2.1.2)
        (fun z : Z => Nat.decEq (encListNat z.1.1.2) (encListNat z.2.1.2))
        _ _
        (Primrec.eq.comp
          (primrec_encListNat.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
          (primrec_encListNat.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
        (Primrec.list_cons.comp
          (Primrec.pair
            (Primrec.nat_add.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
              (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
            (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
        (@Primrec.ite Z (List (ℕ × List ℕ)) _ _
          (fun z : Z => encListNat z.1.1.2 ≤ encListNat z.2.1.2)
          (fun z : Z => Nat.decLe (encListNat z.1.1.2) (encListNat z.2.1.2))
          _ _
          (Primrec.nat_le.comp
            (primrec_encListNat.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
            (primrec_encListNat.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
          (Primrec.list_cons.comp (Primrec.fst.comp Primrec.fst)
            (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
              (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
          (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
            (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))).to₂
    exact (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 0))
      Primrec.snd
      (Primrec.list_rec Primrec.snd (Primrec.list_cons.comp Primrec.fst (Primrec.const [])) hstep)).of_eq
      fun _ => rfl
  have primrec_addPoly : Primrec₂ addPoly :=
    Primrec.list_foldl Primrec.fst Primrec.snd
      (primrec_insertTerm.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)).to₂
  have primrec_mulMonomPoly : Primrec₂ mulMonomPoly :=
    Primrec.list_foldl Primrec.snd (Primrec.const [])
      (primrec_insertTerm.comp
        (Primrec.pair
          (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
          (primrec_mergeMonom.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
        (Primrec.fst.comp Primrec.snd)).to₂
  have primrec_mulPoly : Primrec₂ mulPoly :=
    Primrec.list_foldl Primrec.fst (Primrec.const [])
      (primrec_addPoly.comp (Primrec.fst.comp Primrec.snd)
        (primrec_mulMonomPoly.comp (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))).to₂
  have primrec_factorial : Primrec Nat.factorial :=
    (Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp Primrec.snd (Primrec.succ.comp Primrec.fst)).to₂).of_eq
      fun n => by induction n <;> simp [Nat.factorial, mul_comm, *]
  have primrec_isEmpty_nat : Primrec (@List.isEmpty ℕ) :=
    (Primrec.list_casesOn .id (Primrec.const true) (Primrec.const false).to₂).of_eq fun l => by
      cases l <;> rfl
  have primrec_factPoly : Primrec factPoly := by
    have hconst : Primrec fun p : List (ℕ × List ℕ) =>
        (p.filter fun t => t.2.isEmpty).foldl (fun acc t => acc + t.1) 0 := by
      have hfilt : Primrec fun p : List (ℕ × List ℕ) => p.filter fun t => t.2.isEmpty :=
        (Primrec.listFilter (Primrec.eq.comp (primrec_isEmpty_nat.comp Primrec.snd)
          (Primrec.const true))).comp .id |>.of_eq fun p => by
            congr 1; ext t; cases t.2.isEmpty <;> rfl
      exact Primrec.list_foldl hfilt (Primrec.const 0)
        (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).to₂
    have hrest : Primrec fun p : List (ℕ × List ℕ) => p.filter fun t => !t.2.isEmpty :=
      (Primrec.listFilter (Primrec.eq.comp (primrec_isEmpty_nat.comp Primrec.snd)
        (Primrec.const false))).comp .id |>.of_eq fun p => by
          congr 1; ext t; cases t.2.isEmpty <;> rfl
    have hbase : Primrec fun r : List (ℕ × List ℕ) => [(1, [2 * encPoly r + 1])] :=
      Primrec.list_cons.comp
        (Primrec.pair (Primrec.const 1)
          (Primrec.list_cons.comp
            (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) primrec_encPoly))
            (Primrec.const [])))
        (Primrec.const [])
    have hrec : Primrec₂ fun (r : List (ℕ × List ℕ)) (n : ℕ) =>
        Nat.rec (motive := fun _ => List (ℕ × List ℕ)) [(1, [2 * encPoly r + 1])]
          (fun k acc => mulPoly (insertTerm (k + 1, []) r) acc) n :=
      Primrec.nat_rec hbase
        (primrec_mulPoly.comp
          (primrec_insertTerm.comp
            (Primrec.pair (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const []))
            Primrec.fst)
          (Primrec.snd.comp Primrec.snd)).to₂
    refine (Primrec.list_casesOn hrest
      (Primrec.list_cons.comp (Primrec.pair (primrec_factorial.comp hconst) (Primrec.const []))
        (Primrec.const []))
      ((hrec.comp (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd)) (hconst.comp Primrec.fst))).to₂).of_eq fun p => ?_
    dsimp only [factPoly]
    cases hp : p.filter fun t => !t.2.isEmpty <;> simp
  have primrec_readTokenPoly : Primrec₂ readTokenPoly := by
    have h0 : Primrec fun st : List (List (ℕ × List ℕ)) => some ([] :: st) :=
      Primrec.option_some.comp (Primrec.list_cons.comp (Primrec.const []) .id)
    have h1 : Primrec fun st : List (List (ℕ × List ℕ)) => some ([(1, [])] :: st) :=
      Primrec.option_some.comp (Primrec.list_cons.comp (Primrec.const [(1, [])]) .id)
    have h2 : Primrec fun st : List (List (ℕ × List ℕ)) =>
        match st with
        | right :: left :: rest => some (addPoly left right :: rest)
        | _ => none :=
      (Primrec.list_casesOn .id (Primrec.const none)
        (Primrec.list_casesOn (Primrec.snd.comp Primrec.snd) (Primrec.const none)
          (Primrec.option_some.comp (Primrec.list_cons.comp
            (primrec_addPoly.comp (Primrec.fst.comp Primrec.snd)
              (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
            (Primrec.snd.comp Primrec.snd))).to₂).to₂).of_eq fun st => by
        rcases st with _ | ⟨r, _ | ⟨l, rest⟩⟩ <;> rfl
    have h3 : Primrec fun st : List (List (ℕ × List ℕ)) =>
        match st with
        | right :: left :: rest => some (mulPoly left right :: rest)
        | _ => none :=
      (Primrec.list_casesOn .id (Primrec.const none)
        (Primrec.list_casesOn (Primrec.snd.comp Primrec.snd) (Primrec.const none)
          (Primrec.option_some.comp (Primrec.list_cons.comp
            (primrec_mulPoly.comp (Primrec.fst.comp Primrec.snd)
              (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
            (Primrec.snd.comp Primrec.snd))).to₂).to₂).of_eq fun st => by
        rcases st with _ | ⟨r, _ | ⟨l, rest⟩⟩ <;> rfl
    have h4 : Primrec fun st : List (List (ℕ × List ℕ)) =>
        match st with
        | arg :: rest => some (factPoly arg :: rest)
        | _ => none :=
      (Primrec.list_casesOn .id (Primrec.const none)
        (Primrec.option_some.comp (Primrec.list_cons.comp
          (primrec_factPoly.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.snd.comp Primrec.snd))).to₂).of_eq fun st => by
        rcases st with _ | ⟨arg, rest⟩ <;> rfl
    have h5 : Primrec₂ fun (i : ℕ) (st : List (List (ℕ × List ℕ))) =>
        some ([(1, [2 * i])] :: st) :=
      (Primrec.option_some.comp (Primrec.list_cons.comp
        (Primrec.list_cons.comp
          (Primrec.pair (Primrec.const 1)
            (Primrec.list_cons.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst)
              (Primrec.const [])))
          (Primrec.const []))
        Primrec.snd)).to₂
    refine (Primrec.nat_casesOn Primrec.snd (h0.comp Primrec.fst)
      (Primrec.nat_casesOn Primrec.snd (h1.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.nat_casesOn Primrec.snd (h2.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.nat_casesOn Primrec.snd
            (h3.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
            (Primrec.nat_casesOn Primrec.snd
              (h4.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp
                (Primrec.fst.comp Primrec.fst)))))
              (h5.comp Primrec.snd (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp
                (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))))).to₂).to₂).to₂).to₂).to₂).of_eq
      fun ⟨st, tok⟩ => ?_
    rcases tok with _ | _ | _ | _ | _ | i <;> rfl
  have primrec_parseNorm : Primrec parseNorm := by
    have hfold : Primrec fun tokens : List ℕ =>
        tokens.foldl (fun o tok => o.bind fun st => readTokenPoly st tok) (some []) :=
      Primrec.list_foldl .id (Primrec.const (some []))
        (Primrec.option_bind (Primrec.fst.comp Primrec.snd)
          (primrec_readTokenPoly.comp Primrec.snd
            (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).to₂).to₂
    refine (Primrec.option_casesOn hfold (Primrec.const none)
      (Primrec.list_casesOn Primrec.snd (Primrec.const none)
        (Primrec.list_casesOn (Primrec.snd.comp Primrec.snd)
          (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.const none).to₂).to₂).to₂).of_eq fun tokens => ?_
    dsimp only [parseNorm]
    generalize tokens.foldl (fun o tok => o.bind fun st => readTokenPoly st tok) (some []) = res
    rcases res with _ | st
    · rfl
    · rcases st with _ | ⟨p, _ | _⟩ <;> rfl
  have computable_sameNF :
      ComputablePred (fun input : List ℕ × List ℕ =>
        ∃ l r : Term, parse input.1 = some l ∧ parse input.2 = some r ∧
          normTerm l = normTerm r) := by
    have hp : PrimrecPred (fun input : List ℕ × List ℕ =>
        ∃ p : List (ℕ × List ℕ), parseNorm input.1 = some p ∧ parseNorm input.2 = some p) := by
      have hq : PrimrecPred (fun input : List ℕ × List ℕ =>
          (parseNorm input.1).isSome ∧ parseNorm input.1 = parseNorm input.2) :=
        PrimrecPred.and
          (Primrec.eq.comp (Primrec.option_isSome.comp (primrec_parseNorm.comp Primrec.fst))
            (Primrec.const true))
          (Primrec.eq.comp (primrec_parseNorm.comp Primrec.fst) (primrec_parseNorm.comp Primrec.snd))
      refine hq.of_eq fun input => ?_
      constructor
      · rintro ⟨hs, heq⟩
        cases h1p : parseNorm input.1 with
        | none => simp [h1p] at hs
        | some p => exact ⟨p, rfl, heq.symm.trans h1p⟩
      · rintro ⟨p, hp1, hp2⟩
        exact ⟨by simp [hp1], hp1.trans hp2.symm⟩
    refine (hp.of_eq fun input => ?_).computablePred
    simp only [parseNorm_eq]
    constructor
    · rintro ⟨p, hp1, hp2⟩
      cases hl : parse input.1 with
      | none => simp [hl] at hp1
      | some l =>
        cases hr : parse input.2 with
        | none => simp [hr] at hp2
        | some r =>
          simp only [hl, hr, Option.map_some, Option.some.injEq] at hp1 hp2
          exact ⟨l, r, rfl, rfl, hp1.trans hp2.symm⟩
    · rintro ⟨l, r, hl, hr, heq⟩
      exact ⟨normTerm l, by simp [hl], by simp [hr, heq]⟩
  let onlyVarZero : Term → Prop :=
    Term.rec True True (fun i => i = 0) (fun _ _ a b => a ∧ b) (fun _ _ a b => a ∧ b) fun _ a => a
  let subst (s : ℕ → Term) : Term → Term :=
    Term.rec .zero .one s (fun _ _ => .add) (fun _ _ => .mul) fun _ => .factorial
  have onlyVarZero_subst : ∀ {s : ℕ → Term}, (∀ i, onlyVarZero (s i)) → ∀ t : Term,
      onlyVarZero (subst s t) := by
    intro s hs t
    induction t with
    | zero => trivial
    | one => trivial
    | var i => exact hs i
    | add l r ihl ihr => exact ⟨ihl, ihr⟩
    | mul l r ihl ihr => exact ⟨ihl, ihr⟩
    | factorial arg ih => exact ih
  have eval_subst : ∀ (s : ℕ → Term) (env : ℕ → ℕ) (t : Term),
      (subst s t).eval env = t.eval fun i => (s i).eval env := by
    intro s env t
    induction t with
    | zero => rfl
    | one => rfl
    | var i => rfl
    | add l r ihl ihr => simp [subst, Term.eval, ihl, ihr]
    | mul l r ihl ihr => simp [subst, Term.eval, ihl, ihr]
    | factorial arg ih => simp [subst, Term.eval, ih]
  refine ComputablePred.of_eq computable_sameNF fun input => ?_
  constructor
  · rintro ⟨l, r, hl, hr, heq⟩
    refine ⟨l, r, hl, hr, fun a => ?_⟩
    rw [← evalPoly_normTerm a l, ← evalPoly_normTerm a r, heq]
  · rintro ⟨l, r, hl, hr, heval⟩
    refine ⟨l, r, hl, hr, ?_⟩
    exact Classical.byContradiction fun hne => by
      obtain ⟨s, hs, hsne⟩ := h2 l r hne
      apply hsne
      refine h1 (subst s l) (subst s r) (onlyVarZero_subst hs l) (onlyVarZero_subst hs r) fun n => ?_
      rw [eval_subst, eval_subst]
      exact heval fun i => (s i).eval (fun _ => n)

end OMA.R_mo_486328_R1
