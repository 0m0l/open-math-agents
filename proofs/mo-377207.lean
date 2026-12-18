import OMAStatements.S_mo_377207

namespace OMA.S_mo_377207

/-! ## Part 1: Silver's Uncountability Criterion for EM Well-Foundedness -/

private theorem not_wf_iff_desc {α : Type} {r : α → α → Prop} :
    ¬ WellFounded r → ∃ f : Nat → α, ∀ k, r (f (k + 1)) (f k) := by
  intro hnw
  have hex : ∃ x : α, ¬ Acc r x := Classical.byContradiction fun h =>
    hnw (WellFounded.intro fun x => Classical.byContradiction fun hna => h ⟨x, hna⟩)
  have hstep : ∀ x : α, ¬ Acc r x → ∃ y : α, r y x ∧ ¬ Acc r y := by
    intro x hna
    exact Classical.byContradiction fun h =>
      hna (Acc.intro x fun y hy => Classical.byContradiction fun hnay => h ⟨y, hy, hnay⟩)
  let next : { x : α // ¬ Acc r x } → { x : α // ¬ Acc r x } := fun ⟨x, hx⟩ =>
    let y := Classical.choose (hstep x hx)
    ⟨y, (Classical.choose_spec (hstep x hx)).2⟩
  let x₀ : { x : α // ¬ Acc r x } := ⟨Classical.choose hex, Classical.choose_spec hex⟩
  let seq : Nat → { x : α // ¬ Acc r x } := Nat.rec x₀ (fun _ prev => next prev)
  refine ⟨fun k => (seq k).1, fun k => ?_⟩
  exact (Classical.choose_spec (hstep (seq k).1 (seq k).2)).1

private theorem wf_no_desc {α : Type} {r : α → α → Prop} (hwf : WellFounded r)
    (f : Nat → α) (hf : ∀ k, r (f (k + 1)) (f k)) : False := by
  have hacc : ∀ x, Acc r x → ∀ k, f k = x → False := by
    intro x hacc
    induction hacc with
    | intro x _ ih =>
      intro k hk
      subst hk
      exact ih (f (k + 1)) (hf k) (k + 1) rfl
  exact hacc (f 0) (hwf.apply (f 0)) 0 rfl

private def cantorPair (a b : Nat) : Nat :=
  (a + b) * (a + b + 1) / 2 + b

private theorem cantorPair_inj {a₁ b₁ a₂ b₂ : Nat}
    (h : cantorPair a₁ b₁ = cantorPair a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have htri : ∀ s : Nat, 2 * (s * (s + 1) / 2) = s * (s + 1) := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih =>
      have h1 : (s + 1) * (s + 1 + 1) = s * (s + 1) + 2 * (s + 1) := by
        rw [Nat.succ_mul, Nat.mul_succ, Nat.mul_succ]; omega
      rw [h1, Nat.add_mul_div_left _ _ (by decide)]
      omega
  have hs1 := htri (a₁ + b₁)
  have hs2 := htri (a₂ + b₂)
  have hsum : a₁ + b₁ = a₂ + b₂ := by
    rcases Nat.lt_trichotomy (a₁ + b₁) (a₂ + b₂) with hlt | heq | hgt
    · have hle : a₁ + b₁ + 1 ≤ a₂ + b₂ := hlt
      have hmul : (a₁ + b₁ + 1) * (a₁ + b₁ + 2) ≤ (a₂ + b₂) * (a₂ + b₂ + 1) :=
        Nat.mul_le_mul hle (by omega)
      have hexp : (a₁ + b₁ + 1) * (a₁ + b₁ + 2) = (a₁ + b₁) * (a₁ + b₁ + 1) + 2 * (a₁ + b₁ + 1) := by
        rw [Nat.succ_mul, Nat.mul_succ, Nat.mul_succ]; omega
      simp only [cantorPair] at h
      omega
    · exact heq
    · have hle : a₂ + b₂ + 1 ≤ a₁ + b₁ := hgt
      have hmul : (a₂ + b₂ + 1) * (a₂ + b₂ + 2) ≤ (a₁ + b₁) * (a₁ + b₁ + 1) :=
        Nat.mul_le_mul hle (by omega)
      have hexp : (a₂ + b₂ + 1) * (a₂ + b₂ + 2) = (a₂ + b₂) * (a₂ + b₂ + 1) + 2 * (a₂ + b₂ + 1) := by
        rw [Nat.succ_mul, Nat.mul_succ, Nat.mul_succ]; omega
      simp only [cantorPair] at h
      omega
  simp only [cantorPair, hsum] at h
  omega

private theorem emLt_map {L : FOLang} {B : EMBlueprint L} {A C : LinOrd}
    (e : StrictMonoEmbed A C) {p₁ p₂ : PreElem L A} (h : emLt B A p₁ p₂) :
    emLt B C
      ⟨p₁.n, p₁.term, fun i => e.toFun (p₁.tuple i), fun i j hij => e.map_lt (p₁.hinc i j hij)⟩
      ⟨p₂.n, p₂.term, fun i => e.toFun (p₂.tuple i), fun i j hij => e.map_lt (p₂.hinc i j hij)⟩ := by
  rcases h with ⟨m, c, hinc, σ₁, σ₂, h₁, h₂, hholds⟩
  exact ⟨m, fun i => e.toFun (c i), fun i j hij => e.map_lt (hinc i j hij), σ₁, σ₂,
    fun i => congrArg e.toFun (h₁ i), fun j => congrArg e.toFun (h₂ j), hholds⟩

private theorem part1_silver_wf (L : FOLang) (B : EMBlueprint L) (I : LinOrd)
    (hI : IsUncountableWellOrder I) (hwfI : WellFounded (emLt B I))
    (J : LinOrd) (hJ : IsWellOrder J) : WellFounded (emLt B J) := by
  apply Classical.byContradiction
  intro hnw
  rcases not_wf_iff_desc hnw with ⟨p, hp⟩
  -- For each k, pick the witness (m_k, c_k, ...) for emLt B J (p (k+1)) (p k)
  let wit (k : Nat) := Classical.choose (hp k)
  let cWit (k : Nat) : Fin (wit k) → J.Carrier := Classical.choose (Classical.choose_spec (hp k))
  let inS (x : J.Carrier) : Prop :=
    ∃ k : Nat, (∃ i : Fin (p k).n, (p k).tuple i = x) ∨ (∃ i : Fin (wit k), cWit k i = x)
  let S : LinOrd := {
    Carrier := { x : J.Carrier // inS x }
    lt := fun x y => J.lt x.1 y.1
    irrefl := fun x => J.irrefl x.1
    trans := fun h1 h2 => J.trans h1 h2
    trichot := fun x y => by
      rcases J.trichot x.1 y.1 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr h)
  }
  have hSwf : IsWellOrder S := InvImage.wf Subtype.val hJ
  have hScount : IsCountable S.Carrier := by
    let encode : S.Carrier → Nat := fun ⟨x, hx⟩ =>
      letI := Classical.propDecidable
      let k := Classical.choose hx
      have hk := Classical.choose_spec hx
      if h : ∃ i : Fin (p k).n, (p k).tuple i = x then
        cantorPair (2 * k) (Classical.choose h).val
      else
        cantorPair (2 * k + 1) (Classical.choose (hk.resolve_left h)).val
    refine ⟨encode, fun ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ heq => ?_⟩
    apply Subtype.ext
    dsimp only
    simp only [encode] at heq
    split at heq <;> split at heq
    · rcases cantorPair_inj heq with ⟨hk, hi⟩
      have hk' : Classical.choose hx₁ = Classical.choose hx₂ := by omega
      have h1 := Classical.choose_spec ‹∃ i : Fin (p (Classical.choose hx₁)).n, _›
      have h2 := Classical.choose_spec ‹∃ i : Fin (p (Classical.choose hx₂)).n, _›
      have haux : ∀ {k₁ k₂ : Nat} (heqk : k₁ = k₂) (i₁ : Fin (p k₁).n) (i₂ : Fin (p k₂).n),
          i₁.val = i₂.val → (p k₁).tuple i₁ = (p k₂).tuple i₂ := by
        intro k₁ k₂ heqk; subst heqk; intro i₁ i₂ heqi; rw [Fin.ext heqi]
      rw [← h1, ← h2]
      exact haux hk' _ _ hi
    · rcases cantorPair_inj heq with ⟨hk, _⟩; omega
    · rcases cantorPair_inj heq with ⟨hk, _⟩; omega
    · rcases cantorPair_inj heq with ⟨hk, hi⟩
      have hk' : Classical.choose hx₁ = Classical.choose hx₂ := by omega
      have h1 := Classical.choose_spec ((Classical.choose_spec hx₁).resolve_left ‹_›)
      have h2 := Classical.choose_spec ((Classical.choose_spec hx₂).resolve_left ‹_›)
      have haux : ∀ {k₁ k₂ : Nat} (heqk : k₁ = k₂) (i₁ : Fin (wit k₁)) (i₂ : Fin (wit k₂)),
          i₁.val = i₂.val → cWit k₁ i₁ = cWit k₂ i₂ := by
        intro k₁ k₂ heqk; subst heqk; intro i₁ i₂ heqi; rw [Fin.ext heqi]
      rw [← h1, ← h2]
      exact haux hk' _ _ hi
  rcases hI.2 S hSwf hScount with ⟨e⟩
  let q : Nat → PreElem L I := fun k =>
    ⟨(p k).n, (p k).term,
     fun i => e.toFun ⟨(p k).tuple i, ⟨k, Or.inl ⟨i, rfl⟩⟩⟩,
     fun i j hij => e.map_lt ((p k).hinc i j hij)⟩
  have hq : ∀ k, emLt B I (q (k + 1)) (q k) := by
    intro k
    have hspec := Classical.choose_spec (Classical.choose_spec (hp k))
    rcases hspec with ⟨hinc, σ₁, σ₂, h₁, h₂, hholds⟩
    exact ⟨wit k,
      fun i => e.toFun ⟨cWit k i, ⟨k, Or.inr ⟨i, rfl⟩⟩⟩,
      fun i j hij => e.map_lt (hinc i j hij),
      σ₁, σ₂,
      fun i => congrArg e.toFun (Subtype.ext (h₁ i)),
      fun j => congrArg e.toFun (Subtype.ext (h₂ j)),
      hholds⟩
  exact wf_no_desc hwfI q hq

/-! ## Part 3: Silver's Remarkability Theorem for Uncountable Indiscernibles -/

private theorem part3_remarkability (L : FOLang) (M : Structure L) (I : LinOrd)
    (ι : I.Carrier → M.Dom) (hInd : IsOrderIndiscernibles M I ι)
    (hγ₀ : ∃ γ₀ : I.Carrier,
      IsCountable { x : M.Dom // structLt M x (ι γ₀) } ∧
      ¬ IsCountable { δ : I.Carrier // I.lt γ₀ δ })
    (t : Term L 2)
    (ht : ∀ γ δ, I.lt γ δ →
      structLt M (evalTerm M (fun i => if i.val = 0 then ι γ else ι δ) t) (ι γ))
    (γ δ₁ δ₂ : I.Carrier) (h₁ : I.lt γ δ₁) (h₂ : I.lt δ₁ δ₂) :
    evalTerm M (fun i => if i.val = 0 then ι γ else ι δ₁) t =
    evalTerm M (fun i => if i.val = 0 then ι γ else ι δ₂) t := by
  rcases hγ₀ with ⟨γ₀, ⟨f, hf⟩, hunc⟩
  have hcol : ∃ d₁ d₂ : { δ : I.Carrier // I.lt γ₀ δ }, d₁ ≠ d₂ ∧
      evalTerm M (fun i => if i.val = 0 then ι γ₀ else ι d₁.1) t =
      evalTerm M (fun i => if i.val = 0 then ι γ₀ else ι d₂.1) t := by
    apply Classical.byContradiction
    intro hno
    apply hunc
    refine ⟨fun d => f ⟨evalTerm M (fun i => if i.val = 0 then ι γ₀ else ι d.1) t, ht γ₀ d.1 d.2⟩, ?_⟩
    intro d₁ d₂ heq
    have hsub := hf _ _ heq
    have hval : evalTerm M (fun i => if i.val = 0 then ι γ₀ else ι d₁.1) t =
        evalTerm M (fun i => if i.val = 0 then ι γ₀ else ι d₂.1) t :=
      congrArg Subtype.val hsub
    exact Classical.byContradiction fun hne => hno ⟨d₁, d₂, hne, hval⟩
  rcases hcol with ⟨⟨d₁, hd₁⟩, ⟨d₂, hd₂⟩, hne, heq⟩
  have hpair : ∃ e₁ e₂ : I.Carrier, I.lt γ₀ e₁ ∧ I.lt e₁ e₂ ∧
      evalTerm M (fun i => if i.val = 0 then ι γ₀ else ι e₁) t =
      evalTerm M (fun i => if i.val = 0 then ι γ₀ else ι e₂) t := by
    rcases I.trichot d₁ d₂ with hlt | rfl | hgt
    · exact ⟨d₁, d₂, hd₁, hlt, heq⟩
    · exact False.elim (hne rfl)
    · exact ⟨d₂, d₁, hd₂, hgt, heq.symm⟩
  rcases hpair with ⟨e₁, e₂, he₁, he₂, hEq0⟩
  let σ₁ : Fin 2 → Fin 3 := fun i => if i.val = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
  let σ₂ : Fin 2 → Fin 3 := fun i => if i.val = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩
  let φ : Formula L 3 := .eq (renameTerm σ₁ t) (renameTerm σ₂ t)
  have heval_rename : ∀ (env : Fin 3 → M.Dom) (σ : Fin 2 → Fin 3) (s : Term L 2),
      evalTerm M env (renameTerm σ s) = evalTerm M (fun i => env (σ i)) s := by
    intro env σ s
    induction s with
    | var i => rfl
    | app fn args ih =>
      simp only [renameTerm, evalTerm]
      congr 1; funext j; exact ih j
  let a : Fin 3 → I.Carrier := fun i =>
    match i with | ⟨0, _⟩ => γ₀ | ⟨1, _⟩ => e₁ | ⟨2, _⟩ => e₂
  let b : Fin 3 → I.Carrier := fun i =>
    match i with | ⟨0, _⟩ => γ | ⟨1, _⟩ => δ₁ | ⟨2, _⟩ => δ₂
  have ha : IsStrictInc I a := by
    intro i j hij
    match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => exact he₁
    | ⟨0, _⟩, ⟨2, _⟩ => exact I.trans he₁ he₂
    | ⟨1, _⟩, ⟨2, _⟩ => exact he₂
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ =>
      dsimp only at hij; omega
  have hb : IsStrictInc I b := by
    intro i j hij
    match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => exact h₁
    | ⟨0, _⟩, ⟨2, _⟩ => exact I.trans h₁ h₂
    | ⟨1, _⟩, ⟨2, _⟩ => exact h₂
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ =>
      dsimp only at hij; omega
  have hiff := hInd.2 3 φ a b ha hb
  simp only [φ, Satisfies, heval_rename] at hiff
  have ha1 : (fun i : Fin 2 => ι (a (σ₁ i))) = fun i => if i.val = 0 then ι γ₀ else ι e₁ := by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have ha2 : (fun i : Fin 2 => ι (a (σ₂ i))) = fun i => if i.val = 0 then ι γ₀ else ι e₂ := by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have hb1 : (fun i : Fin 2 => ι (b (σ₁ i))) = fun i => if i.val = 0 then ι γ else ι δ₁ := by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have hb2 : (fun i : Fin 2 => ι (b (σ₂ i))) = fun i => if i.val = 0 then ι γ else ι δ₂ := by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  rw [ha1, ha2, hb1, hb2] at hiff
  exact hiff.mp hEq0

/-! ## Part 2: Concrete `(L₀, B₀, t₀)` Separating Countable and Uncountable Well-Foundedness -/

-- Rationals from first principles (for a homogeneous dense linear order without endpoints)
private structure QRaw where
  num : Int
  den : Nat
  den_pos : 0 < den

private def qEqv (x y : QRaw) : Prop :=
  x.num * Int.ofNat y.den = y.num * Int.ofNat x.den

private theorem qEqv_refl (x : QRaw) : qEqv x x := rfl

private theorem qEqv_symm {x y : QRaw} (h : qEqv x y) : qEqv y x := h.symm

private theorem qEqv_trans {x y z : QRaw} (h1 : qEqv x y) (h2 : qEqv y z) : qEqv x z := by
  unfold qEqv at h1 h2 ⊢
  have hmul : x.num * Int.ofNat z.den * Int.ofNat y.den =
      z.num * Int.ofNat x.den * Int.ofNat y.den := by
    calc x.num * Int.ofNat z.den * Int.ofNat y.den
        = (x.num * Int.ofNat y.den) * Int.ofNat z.den := by ac_rfl
      _ = (y.num * Int.ofNat x.den) * Int.ofNat z.den := by rw [h1]
      _ = (y.num * Int.ofNat z.den) * Int.ofNat x.den := by ac_rfl
      _ = (z.num * Int.ofNat y.den) * Int.ofNat x.den := by rw [h2]
      _ = z.num * Int.ofNat x.den * Int.ofNat y.den := by ac_rfl
  have hne : Int.ofNat y.den ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt y.den_pos)
  exact Int.eq_of_mul_eq_mul_right hne hmul

private def qSetoid : Setoid QRaw :=
  ⟨qEqv, ⟨qEqv_refl, qEqv_symm, qEqv_trans⟩⟩

private abbrev Q := Quotient qSetoid

private def qOfInt (z : Int) : Q := Quotient.mk qSetoid ⟨z, 1, Nat.zero_lt_one⟩

private def qAddRaw (x y : QRaw) : QRaw :=
  ⟨x.num * Int.ofNat y.den + y.num * Int.ofNat x.den, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

private def qSubRaw (x y : QRaw) : QRaw :=
  ⟨x.num * Int.ofNat y.den - y.num * Int.ofNat x.den, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

private def qMulRaw (x y : QRaw) : QRaw :=
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

private def qLtRaw (x y : QRaw) : Prop :=
  x.num * Int.ofNat y.den < y.num * Int.ofNat x.den

private theorem qLtRaw_congr {x₁ x₂ y₁ y₂ : QRaw} (hx : qEqv x₁ x₂) (hy : qEqv y₁ y₂) :
    qLtRaw x₁ y₁ = qLtRaw x₂ y₂ := by
  apply propext
  unfold qLtRaw
  unfold qEqv at hx hy
  have hd1 : (0 : Int) < Int.ofNat x₂.den * Int.ofNat y₂.den :=
    Int.mul_pos (Int.ofNat_lt.mpr x₂.den_pos) (Int.ofNat_lt.mpr y₂.den_pos)
  have hd2 : (0 : Int) < Int.ofNat x₁.den * Int.ofNat y₁.den :=
    Int.mul_pos (Int.ofNat_lt.mpr x₁.den_pos) (Int.ofNat_lt.mpr y₁.den_pos)
  constructor
  · intro h
    have h1 := Int.mul_lt_mul_of_pos_right h hd1
    have hl : x₁.num * Int.ofNat y₁.den * (Int.ofNat x₂.den * Int.ofNat y₂.den) =
        (x₂.num * Int.ofNat y₂.den) * (Int.ofNat x₁.den * Int.ofNat y₁.den) := by
      calc x₁.num * Int.ofNat y₁.den * (Int.ofNat x₂.den * Int.ofNat y₂.den)
          = (x₁.num * Int.ofNat x₂.den) * (Int.ofNat y₁.den * Int.ofNat y₂.den) := by ac_rfl
        _ = (x₂.num * Int.ofNat x₁.den) * (Int.ofNat y₁.den * Int.ofNat y₂.den) := by rw [hx]
        _ = (x₂.num * Int.ofNat y₂.den) * (Int.ofNat x₁.den * Int.ofNat y₁.den) := by ac_rfl
    have hr : y₁.num * Int.ofNat x₁.den * (Int.ofNat x₂.den * Int.ofNat y₂.den) =
        (y₂.num * Int.ofNat x₂.den) * (Int.ofNat x₁.den * Int.ofNat y₁.den) := by
      calc y₁.num * Int.ofNat x₁.den * (Int.ofNat x₂.den * Int.ofNat y₂.den)
          = (y₁.num * Int.ofNat y₂.den) * (Int.ofNat x₁.den * Int.ofNat x₂.den) := by ac_rfl
        _ = (y₂.num * Int.ofNat y₁.den) * (Int.ofNat x₁.den * Int.ofNat x₂.den) := by rw [hy]
        _ = (y₂.num * Int.ofNat x₂.den) * (Int.ofNat x₁.den * Int.ofNat y₁.den) := by ac_rfl
    rw [hl, hr] at h1
    exact Int.lt_of_mul_lt_mul_right h1 (by omega)
  · intro h
    have h1 := Int.mul_lt_mul_of_pos_right h hd2
    have hl : x₂.num * Int.ofNat y₂.den * (Int.ofNat x₁.den * Int.ofNat y₁.den) =
        (x₁.num * Int.ofNat y₁.den) * (Int.ofNat x₂.den * Int.ofNat y₂.den) := by
      calc x₂.num * Int.ofNat y₂.den * (Int.ofNat x₁.den * Int.ofNat y₁.den)
          = (x₂.num * Int.ofNat x₁.den) * (Int.ofNat y₁.den * Int.ofNat y₂.den) := by ac_rfl
        _ = (x₁.num * Int.ofNat x₂.den) * (Int.ofNat y₁.den * Int.ofNat y₂.den) := by rw [← hx]
        _ = (x₁.num * Int.ofNat y₁.den) * (Int.ofNat x₂.den * Int.ofNat y₂.den) := by ac_rfl
    have hr : y₂.num * Int.ofNat x₂.den * (Int.ofNat x₁.den * Int.ofNat y₁.den) =
        (y₁.num * Int.ofNat x₁.den) * (Int.ofNat x₂.den * Int.ofNat y₂.den) := by
      calc y₂.num * Int.ofNat x₂.den * (Int.ofNat x₁.den * Int.ofNat y₁.den)
          = (y₂.num * Int.ofNat y₁.den) * (Int.ofNat x₁.den * Int.ofNat x₂.den) := by ac_rfl
        _ = (y₁.num * Int.ofNat y₂.den) * (Int.ofNat x₁.den * Int.ofNat x₂.den) := by rw [← hy]
        _ = (y₁.num * Int.ofNat x₁.den) * (Int.ofNat x₂.den * Int.ofNat y₂.den) := by ac_rfl
    rw [hl, hr] at h1
    exact Int.lt_of_mul_lt_mul_right h1 (by omega)

private def qLt : Q → Q → Prop :=
  Quotient.lift₂ qLtRaw (fun _ _ _ _ hx hy => qLtRaw_congr hx hy)

private def qOrder : LinOrd where
  Carrier := Q
  lt := qLt
  irrefl := fun x => Quotient.inductionOn x fun a => by
    change ¬ (a.num * Int.ofNat a.den < a.num * Int.ofNat a.den); omega
  trans := fun {x y z} => Quotient.inductionOn₃ x y z fun a b c h1 h2 => by
    change a.num * Int.ofNat b.den < b.num * Int.ofNat a.den at h1
    change b.num * Int.ofNat c.den < c.num * Int.ofNat b.den at h2
    change a.num * Int.ofNat c.den < c.num * Int.ofNat a.den
    have hbd : (0 : Int) < Int.ofNat b.den := Int.ofNat_lt.mpr b.den_pos
    have hcd : (0 : Int) < Int.ofNat c.den := Int.ofNat_lt.mpr c.den_pos
    have had : (0 : Int) < Int.ofNat a.den := Int.ofNat_lt.mpr a.den_pos
    have m1 := Int.mul_lt_mul_of_pos_right h1 hcd
    have m2 := Int.mul_lt_mul_of_pos_right h2 had
    have eq1 : b.num * Int.ofNat a.den * Int.ofNat c.den =
        b.num * Int.ofNat c.den * Int.ofNat a.den := by ac_rfl
    have eq2 : a.num * Int.ofNat b.den * Int.ofNat c.den =
        (a.num * Int.ofNat c.den) * Int.ofNat b.den := by ac_rfl
    have eq3 : c.num * Int.ofNat b.den * Int.ofNat a.den =
        (c.num * Int.ofNat a.den) * Int.ofNat b.den := by ac_rfl
    rw [eq1] at m1
    have m3 := Int.lt_trans m1 m2
    rw [eq2, eq3] at m3
    exact Int.lt_of_mul_lt_mul_right m3 (by omega)
  trichot := fun x y => Quotient.inductionOn₂ x y fun a b => by
    change (a.num * Int.ofNat b.den < b.num * Int.ofNat a.den) ∨
      Quotient.mk qSetoid a = Quotient.mk qSetoid b ∨
      (b.num * Int.ofNat a.den < a.num * Int.ofNat b.den)
    rcases Int.lt_trichotomy (a.num * Int.ofNat b.den) (b.num * Int.ofNat a.den) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Quotient.sound h))
    · exact Or.inr (Or.inr h)

private def qAdd : Q → Q → Q :=
  Quotient.lift₂ (fun x y => Quotient.mk qSetoid (qAddRaw x y)) (fun x₁ y₁ x₂ y₂ hx hy => by
    apply Quotient.sound
    change x₁.num * Int.ofNat x₂.den = x₂.num * Int.ofNat x₁.den at hx
    change y₁.num * Int.ofNat y₂.den = y₂.num * Int.ofNat y₁.den at hy
    change (x₁.num * Int.ofNat y₁.den + y₁.num * Int.ofNat x₁.den) * (Int.ofNat x₂.den * Int.ofNat y₂.den) =
      (x₂.num * Int.ofNat y₂.den + y₂.num * Int.ofNat x₂.den) * (Int.ofNat x₁.den * Int.ofNat y₁.den)
    have h1 := Int.add_mul (x₁.num * Int.ofNat y₁.den) (y₁.num * Int.ofNat x₁.den) (Int.ofNat x₂.den * Int.ofNat y₂.den)
    have h2 := Int.add_mul (x₂.num * Int.ofNat y₂.den) (y₂.num * Int.ofNat x₂.den) (Int.ofNat x₁.den * Int.ofNat y₁.den)
    have e1 : x₁.num * Int.ofNat y₁.den * (Int.ofNat x₂.den * Int.ofNat y₂.den) =
        x₂.num * Int.ofNat y₂.den * (Int.ofNat x₁.den * Int.ofNat y₁.den) := by
      calc _ = (x₁.num * Int.ofNat x₂.den) * (Int.ofNat y₁.den * Int.ofNat y₂.den) := by ac_rfl
        _ = (x₂.num * Int.ofNat x₁.den) * (Int.ofNat y₁.den * Int.ofNat y₂.den) := by rw [hx]
        _ = _ := by ac_rfl
    have e2 : y₁.num * Int.ofNat x₁.den * (Int.ofNat x₂.den * Int.ofNat y₂.den) =
        y₂.num * Int.ofNat x₂.den * (Int.ofNat x₁.den * Int.ofNat y₁.den) := by
      calc _ = (y₁.num * Int.ofNat y₂.den) * (Int.ofNat x₁.den * Int.ofNat x₂.den) := by ac_rfl
        _ = (y₂.num * Int.ofNat y₁.den) * (Int.ofNat x₁.den * Int.ofNat x₂.den) := by rw [hy]
        _ = _ := by ac_rfl
    omega)

private def qSub : Q → Q → Q :=
  Quotient.lift₂ (fun x y => Quotient.mk qSetoid (qSubRaw x y)) (fun x₁ y₁ x₂ y₂ hx hy => by
    apply Quotient.sound
    change x₁.num * Int.ofNat x₂.den = x₂.num * Int.ofNat x₁.den at hx
    change y₁.num * Int.ofNat y₂.den = y₂.num * Int.ofNat y₁.den at hy
    change (x₁.num * Int.ofNat y₁.den - y₁.num * Int.ofNat x₁.den) * (Int.ofNat x₂.den * Int.ofNat y₂.den) =
      (x₂.num * Int.ofNat y₂.den - y₂.num * Int.ofNat x₂.den) * (Int.ofNat x₁.den * Int.ofNat y₁.den)
    have h1 := Int.sub_mul (x₁.num * Int.ofNat y₁.den) (y₁.num * Int.ofNat x₁.den) (Int.ofNat x₂.den * Int.ofNat y₂.den)
    have h2 := Int.sub_mul (x₂.num * Int.ofNat y₂.den) (y₂.num * Int.ofNat x₂.den) (Int.ofNat x₁.den * Int.ofNat y₁.den)
    have e1 : x₁.num * Int.ofNat y₁.den * (Int.ofNat x₂.den * Int.ofNat y₂.den) =
        x₂.num * Int.ofNat y₂.den * (Int.ofNat x₁.den * Int.ofNat y₁.den) := by
      calc _ = (x₁.num * Int.ofNat x₂.den) * (Int.ofNat y₁.den * Int.ofNat y₂.den) := by ac_rfl
        _ = (x₂.num * Int.ofNat x₁.den) * (Int.ofNat y₁.den * Int.ofNat y₂.den) := by rw [hx]
        _ = _ := by ac_rfl
    have e2 : y₁.num * Int.ofNat x₁.den * (Int.ofNat x₂.den * Int.ofNat y₂.den) =
        y₂.num * Int.ofNat x₂.den * (Int.ofNat x₁.den * Int.ofNat y₁.den) := by
      calc _ = (y₁.num * Int.ofNat y₂.den) * (Int.ofNat x₁.den * Int.ofNat x₂.den) := by ac_rfl
        _ = (y₂.num * Int.ofNat y₁.den) * (Int.ofNat x₁.den * Int.ofNat x₂.den) := by rw [hy]
        _ = _ := by ac_rfl
    omega)

private def qMul : Q → Q → Q :=
  Quotient.lift₂ (fun x y => Quotient.mk qSetoid (qMulRaw x y)) (fun x₁ y₁ x₂ y₂ hx hy => by
    apply Quotient.sound
    change x₁.num * Int.ofNat x₂.den = x₂.num * Int.ofNat x₁.den at hx
    change y₁.num * Int.ofNat y₂.den = y₂.num * Int.ofNat y₁.den at hy
    change x₁.num * y₁.num * (Int.ofNat x₂.den * Int.ofNat y₂.den) =
      x₂.num * y₂.num * (Int.ofNat x₁.den * Int.ofNat y₁.den)
    calc x₁.num * y₁.num * (Int.ofNat x₂.den * Int.ofNat y₂.den)
        = (x₁.num * Int.ofNat x₂.den) * (y₁.num * Int.ofNat y₂.den) := by ac_rfl
      _ = (x₂.num * Int.ofNat x₁.den) * (y₂.num * Int.ofNat y₁.den) := by rw [hx, hy]
      _ = x₂.num * y₂.num * (Int.ofNat x₁.den * Int.ofNat y₁.den) := by ac_rfl)

private def qInvPosRaw (x : QRaw) : QRaw :=
  if h : 0 < x.num then ⟨Int.ofNat x.den, x.num.toNat, by omega⟩
  else ⟨1, 1, Nat.zero_lt_one⟩

private def qInv : Q → Q :=
  Quotient.lift (fun x => Quotient.mk qSetoid (qInvPosRaw x)) (fun x y h => by
    apply Quotient.sound
    change x.num * Int.ofNat y.den = y.num * Int.ofNat x.den at h
    change (qInvPosRaw x).num * Int.ofNat (qInvPosRaw y).den =
      (qInvPosRaw y).num * Int.ofNat (qInvPosRaw x).den
    unfold qInvPosRaw
    by_cases hx : 0 < x.num
    · have hy : 0 < y.num := by
        have hxd : (0 : Int) < Int.ofNat x.den := Int.ofNat_lt.mpr x.den_pos
        have hyd : (0 : Int) < Int.ofNat y.den := Int.ofNat_lt.mpr y.den_pos
        have hpos : 0 < x.num * Int.ofNat y.den := Int.mul_pos hx hyd
        rw [h] at hpos
        exact Classical.byContradiction fun hny => by
          have : y.num * Int.ofNat x.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt hxd)
          omega
      simp only [dif_pos hx, dif_pos hy]
      have hx' : Int.ofNat x.num.toNat = x.num := Int.toNat_of_nonneg (Int.le_of_lt hx)
      have hy' : Int.ofNat y.num.toNat = y.num := Int.toNat_of_nonneg (Int.le_of_lt hy)
      rw [hx', hy']
      calc Int.ofNat x.den * y.num = y.num * Int.ofNat x.den := by ac_rfl
        _ = x.num * Int.ofNat y.den := h.symm
        _ = Int.ofNat y.den * x.num := by ac_rfl
    · have hy : ¬ (0 < y.num) := by
        intro hy
        have hxd : (0 : Int) < Int.ofNat x.den := Int.ofNat_lt.mpr x.den_pos
        have hyd : (0 : Int) < Int.ofNat y.den := Int.ofNat_lt.mpr y.den_pos
        have hpos : 0 < y.num * Int.ofNat x.den := Int.mul_pos hy hxd
        rw [← h] at hpos
        have : x.num * Int.ofNat y.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt hyd)
        omega
      simp [hx, hy])

private def qDiv (x y : Q) : Q := qMul x (qInv y)

-- Key Q algebraic and order lemmas
private theorem qAdd_sub_cancel (a b : Q) : qAdd a (qSub b a) = b :=
  Quotient.inductionOn₂ a b fun x y => by
    apply Quotient.sound
    change (x.num * (Int.ofNat y.den * Int.ofNat x.den) +
      (y.num * Int.ofNat x.den - x.num * Int.ofNat y.den) * Int.ofNat x.den) * Int.ofNat y.den =
      y.num * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat x.den))
    rw [Int.add_mul, Int.sub_mul, Int.sub_mul]
    have e3 : x.num * (Int.ofNat y.den * Int.ofNat x.den) * Int.ofNat y.den =
        x.num * Int.ofNat y.den * Int.ofNat x.den * Int.ofNat y.den := by ac_rfl
    have e4 : y.num * Int.ofNat x.den * Int.ofNat x.den * Int.ofNat y.den =
        y.num * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat x.den)) := by ac_rfl
    omega

private theorem qSub_add_cancel (a b : Q) : qSub (qAdd a b) a = b :=
  Quotient.inductionOn₂ a b fun x y => by
    apply Quotient.sound
    change ((x.num * Int.ofNat y.den + y.num * Int.ofNat x.den) * Int.ofNat x.den -
      x.num * (Int.ofNat x.den * Int.ofNat y.den)) * Int.ofNat y.den =
      y.num * (Int.ofNat x.den * Int.ofNat y.den * Int.ofNat x.den)
    rw [Int.sub_mul, Int.add_mul, Int.add_mul]
    have e3 : x.num * (Int.ofNat x.den * Int.ofNat y.den) * Int.ofNat y.den =
        x.num * Int.ofNat y.den * Int.ofNat x.den * Int.ofNat y.den := by ac_rfl
    have e4 : y.num * Int.ofNat x.den * Int.ofNat x.den * Int.ofNat y.den =
        y.num * (Int.ofNat x.den * Int.ofNat y.den * Int.ofNat x.den) := by ac_rfl
    omega

private theorem qAdd_sub_self (a b : Q) : qAdd a (qSub a a) = a := by
  have := qAdd_sub_cancel a a; exact this

private theorem qSub_lt_sub_iff (a x y : Q) : qLt (qSub x a) (qSub y a) ↔ qLt x y :=
  Quotient.inductionOn₃ a x y fun c u v => by
    change (u.num * Int.ofNat c.den - c.num * Int.ofNat u.den) * (Int.ofNat v.den * Int.ofNat c.den) <
      (v.num * Int.ofNat c.den - c.num * Int.ofNat v.den) * (Int.ofNat u.den * Int.ofNat c.den) ↔
      u.num * Int.ofNat v.den < v.num * Int.ofNat u.den
    have e1 := Int.sub_mul (u.num * Int.ofNat c.den) (c.num * Int.ofNat u.den) (Int.ofNat v.den * Int.ofNat c.den)
    have e2 := Int.sub_mul (v.num * Int.ofNat c.den) (c.num * Int.ofNat v.den) (Int.ofNat u.den * Int.ofNat c.den)
    have e3 : c.num * Int.ofNat u.den * (Int.ofNat v.den * Int.ofNat c.den) =
        c.num * Int.ofNat v.den * (Int.ofNat u.den * Int.ofNat c.den) := by ac_rfl
    have e4 : u.num * Int.ofNat c.den * (Int.ofNat v.den * Int.ofNat c.den) =
        (u.num * Int.ofNat v.den) * (Int.ofNat c.den * Int.ofNat c.den) := by ac_rfl
    have e5 : v.num * Int.ofNat c.den * (Int.ofNat u.den * Int.ofNat c.den) =
        (v.num * Int.ofNat u.den) * (Int.ofNat c.den * Int.ofNat c.den) := by ac_rfl
    have hcd : (0 : Int) < Int.ofNat c.den * Int.ofNat c.den :=
      Int.mul_pos (Int.ofNat_lt.mpr c.den_pos) (Int.ofNat_lt.mpr c.den_pos)
    constructor
    · intro h
      have h1 : (u.num * Int.ofNat v.den) * (Int.ofNat c.den * Int.ofNat c.den) <
          (v.num * Int.ofNat u.den) * (Int.ofNat c.den * Int.ofNat c.den) := by omega
      exact Int.lt_of_mul_lt_mul_right h1 (by omega)
    · intro h
      have h1 := Int.mul_lt_mul_of_pos_right h hcd
      omega

private theorem qAdd_lt_add_left_iff (a x y : Q) : qLt (qAdd a x) (qAdd a y) ↔ qLt x y := by
  have h1 := qSub_lt_sub_iff a (qAdd a x) (qAdd a y)
  rw [qSub_add_cancel, qSub_add_cancel] at h1
  exact h1.symm

private theorem qMul_pos_lt_iff {c : Q} (hc : qLt (qOfInt 0) c) (x y : Q) :
    qLt (qMul c x) (qMul c y) ↔ qLt x y :=
  Quotient.inductionOn₃ c x y (fun a u v hc => by
    change 0 * Int.ofNat a.den < a.num * 1 at hc
    rw [Int.zero_mul, Int.mul_one] at hc
    have had : (0 : Int) < Int.ofNat a.den := Int.ofNat_lt.mpr a.den_pos
    have hpos : (0 : Int) < a.num * Int.ofNat a.den := Int.mul_pos hc had
    change a.num * u.num * (Int.ofNat a.den * Int.ofNat v.den) <
      a.num * v.num * (Int.ofNat a.den * Int.ofNat u.den) ↔
      u.num * Int.ofNat v.den < v.num * Int.ofNat u.den
    have e1 : a.num * u.num * (Int.ofNat a.den * Int.ofNat v.den) =
        (u.num * Int.ofNat v.den) * (a.num * Int.ofNat a.den) := by ac_rfl
    have e2 : a.num * v.num * (Int.ofNat a.den * Int.ofNat u.den) =
        (v.num * Int.ofNat u.den) * (a.num * Int.ofNat a.den) := by ac_rfl
    rw [e1, e2]
    exact ⟨fun h => Int.lt_of_mul_lt_mul_right h (by omega),
           fun h => Int.mul_lt_mul_of_pos_right h hpos⟩) hc

private theorem qSub_pos_of_lt {a b : Q} (h : qLt a b) : qLt (qOfInt 0) (qSub b a) :=
  Quotient.inductionOn₂ a b (fun x y h => by
    change x.num * Int.ofNat y.den < y.num * Int.ofNat x.den at h
    change 0 * Int.ofNat (y.den * x.den) < (y.num * Int.ofNat x.den - x.num * Int.ofNat y.den) * 1
    rw [Int.zero_mul, Int.mul_one]
    omega) h

private theorem qDiv_pos {a b : Q} (ha : qLt (qOfInt 0) a) (hb : qLt (qOfInt 0) b) :
    qLt (qOfInt 0) (qDiv a b) :=
  Quotient.inductionOn₂ a b (fun x y ha hb => by
    change 0 * Int.ofNat x.den < x.num * 1 at ha
    change 0 * Int.ofNat y.den < y.num * 1 at hb
    rw [Int.zero_mul, Int.mul_one] at ha hb
    change 0 * Int.ofNat (x.den * (qInvPosRaw y).den) < (x.num * (qInvPosRaw y).num) * 1
    rw [Int.zero_mul, Int.mul_one]
    simp only [qInvPosRaw, dif_pos hb]
    have hyd : (0 : Int) < Int.ofNat y.den := Int.ofNat_lt.mpr y.den_pos
    exact Int.mul_pos ha hyd) ha hb

private theorem qAffine_cancel {a₁ a₂ b₁ b₂ : Q} (ha : qLt a₁ a₂) (hb : qLt b₁ b₂) (x : Q) :
    qAdd a₁ (qMul (qDiv (qSub a₂ a₁) (qSub b₂ b₁))
      (qSub (qAdd b₁ (qMul (qDiv (qSub b₂ b₁) (qSub a₂ a₁)) (qSub x a₁))) b₁)) = x := by
  rw [qSub_add_cancel]
  have h1 : ∀ (u v w : Q), qLt (qOfInt 0) u → qLt (qOfInt 0) v →
      qMul (qDiv u v) (qMul (qDiv v u) w) = w := by
    intro u v w hu hv
    exact Quotient.inductionOn₃ u v w (fun p q r hu hv => by
      change 0 * Int.ofNat p.den < p.num * 1 at hu
      change 0 * Int.ofNat q.den < q.num * 1 at hv
      rw [Int.zero_mul, Int.mul_one] at hu hv
      apply Quotient.sound
      change (p.num * (qInvPosRaw q).num * (q.num * (qInvPosRaw p).num * r.num)) * Int.ofNat r.den =
        r.num * Int.ofNat (p.den * (qInvPosRaw q).den * (q.den * (qInvPosRaw p).den * r.den))
      simp only [qInvPosRaw, dif_pos hu, dif_pos hv]
      have hp' : Int.ofNat p.num.toNat = p.num := Int.toNat_of_nonneg (Int.le_of_lt hu)
      have hq' : Int.ofNat q.num.toNat = q.num := Int.toNat_of_nonneg (Int.le_of_lt hv)
      change (p.num * Int.ofNat q.den * (q.num * Int.ofNat p.den * r.num)) * Int.ofNat r.den =
        r.num * (Int.ofNat p.den * Int.ofNat q.num.toNat * (Int.ofNat q.den * Int.ofNat p.num.toNat * Int.ofNat r.den))
      rw [hp', hq']
      ac_rfl) hu hv
  rw [h1 (qSub a₂ a₁) (qSub b₂ b₁) (qSub x a₁) (qSub_pos_of_lt ha) (qSub_pos_of_lt hb), qAdd_sub_cancel]

private theorem qAffine_at_left {a₁ a₂ b₁ b₂ : Q} (_x : Q) :
    qAdd b₁ (qMul (qDiv (qSub b₂ b₁) (qSub a₂ a₁)) (qSub a₁ a₁)) = b₁ := by
  have h0 : ∀ c : Q, qMul c (qSub a₁ a₁) = qOfInt 0 := fun c =>
    Quotient.inductionOn₂ c a₁ fun p q => by
      apply Quotient.sound
      change (p.num * (q.num * Int.ofNat q.den - q.num * Int.ofNat q.den)) * 1 =
        0 * Int.ofNat (p.den * (q.den * q.den))
      rw [Int.sub_self, Int.mul_zero, Int.zero_mul, Int.zero_mul]
  rw [h0]
  exact Quotient.inductionOn b₁ fun p => by
    apply Quotient.sound
    change (p.num * 1 + 0 * Int.ofNat p.den) * Int.ofNat p.den = p.num * (Int.ofNat p.den * 1)
    rw [Int.mul_one, Int.zero_mul, Int.add_zero, Int.mul_one]

private theorem qAffine_at_right {a₁ a₂ b₁ b₂ : Q} (ha : qLt a₁ a₂) :
    qAdd b₁ (qMul (qDiv (qSub b₂ b₁) (qSub a₂ a₁)) (qSub a₂ a₁)) = b₂ := by
  have h1 : ∀ (u v : Q), qLt (qOfInt 0) v → qMul (qDiv u v) v = u := fun u v hv =>
    Quotient.inductionOn₂ u v (fun p q hv => by
      change 0 * Int.ofNat q.den < q.num * 1 at hv
      rw [Int.zero_mul, Int.mul_one] at hv
      apply Quotient.sound
      change (p.num * (qInvPosRaw q).num * q.num) * Int.ofNat p.den =
        p.num * Int.ofNat (p.den * (qInvPosRaw q).den * q.den)
      simp only [qInvPosRaw, dif_pos hv]
      have hq' : Int.ofNat q.num.toNat = q.num := Int.toNat_of_nonneg (Int.le_of_lt hv)
      change (p.num * Int.ofNat q.den * q.num) * Int.ofNat p.den =
        p.num * (Int.ofNat p.den * Int.ofNat q.num.toNat * Int.ofNat q.den)
      rw [hq']; ac_rfl) hv
  rw [h1 (qSub b₂ b₁) (qSub a₂ a₁) (qSub_pos_of_lt ha), qAdd_sub_cancel]

private theorem qAdd_sub_self_right (b a : Q) : qAdd b (qSub a a) = b :=
  Quotient.inductionOn₂ b a fun p q => by
    apply Quotient.sound
    change (p.num * (Int.ofNat q.den * Int.ofNat q.den) +
      (q.num * Int.ofNat q.den - q.num * Int.ofNat q.den) * Int.ofNat p.den) * Int.ofNat p.den =
      p.num * (Int.ofNat p.den * (Int.ofNat q.den * Int.ofNat q.den))
    rw [Int.sub_self, Int.zero_mul, Int.add_zero]
    ac_rfl

private noncomputable def qPWRec {m : Nat} (a b : Fin (m + 1) → Q) (x : Q) :
    (k : Nat) → k ≤ m → Q
  | 0, _ => qAdd (b ⟨0, Nat.zero_lt_succ m⟩) (qSub x (a ⟨0, Nat.zero_lt_succ m⟩))
  | k + 1, hk =>
    let hk0 : k ≤ m := Nat.le_of_succ_le hk
    let hkm : k < m + 1 := Nat.lt_succ_of_le hk0
    let hk1m : k + 1 < m + 1 := Nat.lt_succ_of_le hk
    letI := Classical.propDecidable
    if qLt x (a ⟨k, hkm⟩) then
      qPWRec a b x k hk0
    else if qLt x (a ⟨k + 1, hk1m⟩) then
      qAdd (b ⟨k, hkm⟩)
        (qMul (qDiv (qSub (b ⟨k + 1, hk1m⟩) (b ⟨k, hkm⟩))
                    (qSub (a ⟨k + 1, hk1m⟩) (a ⟨k, hkm⟩)))
              (qSub x (a ⟨k, hkm⟩)))
    else
      qAdd (b ⟨k + 1, hk1m⟩) (qSub x (a ⟨k + 1, hk1m⟩))

private noncomputable def qAut {n : Nat} (a b : Fin n → Q) (x : Q) : Q :=
  match n with
  | 0 => x
  | m + 1 => qPWRec a b x m (Nat.le_refl m)

private theorem qPWRec_lt_of_lt {m : Nat} (a b : Fin (m + 1) → Q)
    (ha : IsStrictInc qOrder a) (hb : IsStrictInc qOrder b) :
    ∀ (k : Nat) (hk : k ≤ m),
      (∀ x, qLt x (a ⟨k, by omega⟩) → qLt (qPWRec a b x k hk) (b ⟨k, by omega⟩)) ∧
      (∀ x, ¬ qLt x (a ⟨k, by omega⟩) → ¬ qLt (qPWRec a b x k hk) (b ⟨k, by omega⟩)) ∧
      (∀ x y, qLt x y → qLt (qPWRec a b x k hk) (qPWRec a b y k hk)) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp only [qPWRec]
      have h1 := (qSub_lt_sub_iff (a ⟨0, Nat.zero_lt_succ m⟩) x (a ⟨0, Nat.zero_lt_succ m⟩)).mpr hx
      have h2 := (qAdd_lt_add_left_iff (b ⟨0, Nat.zero_lt_succ m⟩) _ _).mpr h1
      rw [qAdd_sub_self_right] at h2
      exact h2
    · intro x hnx
      simp only [qPWRec]
      intro hlt
      have h2 := (qAdd_lt_add_left_iff (b ⟨0, Nat.zero_lt_succ m⟩)
        (qSub x (a ⟨0, Nat.zero_lt_succ m⟩)) (qSub (a ⟨0, Nat.zero_lt_succ m⟩) (a ⟨0, Nat.zero_lt_succ m⟩))).mp
        (by rw [qAdd_sub_self_right]; exact hlt)
      exact hnx ((qSub_lt_sub_iff _ _ _).mp h2)
    · intro x y hxy
      simp only [qPWRec]
      exact (qAdd_lt_add_left_iff _ _ _).mpr ((qSub_lt_sub_iff _ _ _).mpr hxy)
  | succ k ih =>
    intro hk
    rcases ih (by omega) with ⟨ih_lt, ih_ge, ih_mono⟩
    have hak : qLt (a ⟨k, by omega⟩) (a ⟨k + 1, by omega⟩) := ha _ _ (Nat.lt_succ_self k)
    have hbk : qLt (b ⟨k, by omega⟩) (b ⟨k + 1, by omega⟩) := hb _ _ (Nat.lt_succ_self k)
    have hslope : qLt (qOfInt 0) (qDiv (qSub (b ⟨k + 1, by omega⟩) (b ⟨k, by omega⟩))
        (qSub (a ⟨k + 1, by omega⟩) (a ⟨k, by omega⟩))) :=
      qDiv_pos (qSub_pos_of_lt hbk) (qSub_pos_of_lt hak)
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp only [qPWRec]
      by_cases h1 : qLt x (a ⟨k, by omega⟩)
      · simp only [if_pos h1]
        exact qOrder.trans (ih_lt x h1) hbk
      · simp only [if_neg h1, if_pos hx]
        have h2 := (qSub_lt_sub_iff (a ⟨k, by omega⟩) x (a ⟨k + 1, by omega⟩)).mpr hx
        have h3 := (qMul_pos_lt_iff hslope _ _).mpr h2
        have h4 := (qAdd_lt_add_left_iff (b ⟨k, by omega⟩) _ _).mpr h3
        rw [qAffine_at_right hak] at h4
        exact h4
    · intro x hnx
      have hnxk : ¬ qLt x (a ⟨k, by omega⟩) := fun h => hnx (qOrder.trans h hak)
      simp only [qPWRec, if_neg hnxk, if_neg hnx]
      intro hlt
      have h2 := (qAdd_lt_add_left_iff (b ⟨k + 1, by omega⟩)
        (qSub x (a ⟨k + 1, by omega⟩)) (qSub (a ⟨k + 1, by omega⟩) (a ⟨k + 1, by omega⟩))).mp
        (by rw [qAdd_sub_self_right]; exact hlt)
      exact hnx ((qSub_lt_sub_iff _ _ _).mp h2)
    · intro x y hxy
      simp only [qPWRec]
      by_cases hx1 : qLt x (a ⟨k, by omega⟩)
      · simp only [if_pos hx1]
        by_cases hy1 : qLt y (a ⟨k, by omega⟩)
        · simp only [if_pos hy1]; exact ih_mono x y hxy
        · simp only [if_neg hy1]
          have hxlt : qLt (qPWRec a b x k (by omega)) (b ⟨k, by omega⟩) := ih_lt x hx1
          by_cases hy2 : qLt y (a ⟨k + 1, by omega⟩)
          · simp only [if_pos hy2]
            have hge : ¬ qLt (qAdd (b ⟨k, by omega⟩) (qMul (qDiv (qSub (b ⟨k + 1, by omega⟩) (b ⟨k, by omega⟩))
                (qSub (a ⟨k + 1, by omega⟩) (a ⟨k, by omega⟩))) (qSub y (a ⟨k, by omega⟩))))
                (b ⟨k, by omega⟩) := by
              intro hlt
              have hlt' : qLt (qAdd (b ⟨k, by omega⟩) (qMul (qDiv (qSub (b ⟨k + 1, by omega⟩) (b ⟨k, by omega⟩))
                  (qSub (a ⟨k + 1, by omega⟩) (a ⟨k, by omega⟩))) (qSub y (a ⟨k, by omega⟩))))
                (qAdd (b ⟨k, by omega⟩) (qMul (qDiv (qSub (b ⟨k + 1, by omega⟩) (b ⟨k, by omega⟩))
                  (qSub (a ⟨k + 1, by omega⟩) (a ⟨k, by omega⟩))) (qSub (a ⟨k, by omega⟩) (a ⟨k, by omega⟩)))) := by
                rw [qAffine_at_left y]; exact hlt
              have := (qSub_lt_sub_iff _ _ _).mp ((qMul_pos_lt_iff hslope _ _).mp
                ((qAdd_lt_add_left_iff _ _ _).mp hlt'))
              exact hy1 this
            rcases qOrder.trichot (b ⟨k, by omega⟩) _ with hlt | heq | hgt
            · exact qOrder.trans hxlt hlt
            · rw [← heq]; exact hxlt
            · exact False.elim (hge hgt)
          · simp only [if_neg hy2]
            have hge : ¬ qLt (qAdd (b ⟨k + 1, by omega⟩) (qSub y (a ⟨k + 1, by omega⟩)))
                (b ⟨k + 1, by omega⟩) := by
              intro hlt
              have := (qSub_lt_sub_iff _ _ _).mp ((qAdd_lt_add_left_iff (b ⟨k + 1, by omega⟩)
                (qSub y (a ⟨k + 1, by omega⟩)) (qSub (a ⟨k + 1, by omega⟩) (a ⟨k + 1, by omega⟩))).mp
                (by rw [qAdd_sub_self_right]; exact hlt))
              exact hy2 this
            have hxlt2 : qLt (qPWRec a b x k (by omega)) (b ⟨k + 1, by omega⟩) :=
              qOrder.trans hxlt hbk
            rcases qOrder.trichot (b ⟨k + 1, by omega⟩) _ with hlt | heq | hgt
            · exact qOrder.trans hxlt2 hlt
            · rw [← heq]; exact hxlt2
            · exact False.elim (hge hgt)
      · simp only [if_neg hx1]
        have hy1 : ¬ qLt y (a ⟨k, by omega⟩) := fun h => hx1 (qOrder.trans hxy h)
        simp only [if_neg hy1]
        by_cases hx2 : qLt x (a ⟨k + 1, by omega⟩)
        · simp only [if_pos hx2]
          by_cases hy2 : qLt y (a ⟨k + 1, by omega⟩)
          · simp only [if_pos hy2]
            exact (qAdd_lt_add_left_iff _ _ _).mpr ((qMul_pos_lt_iff hslope _ _).mpr
              ((qSub_lt_sub_iff _ _ _).mpr hxy))
          · simp only [if_neg hy2]
            have hxlt : qLt (qAdd (b ⟨k, by omega⟩) (qMul (qDiv (qSub (b ⟨k + 1, by omega⟩) (b ⟨k, by omega⟩))
                (qSub (a ⟨k + 1, by omega⟩) (a ⟨k, by omega⟩))) (qSub x (a ⟨k, by omega⟩))))
                (b ⟨k + 1, by omega⟩) := by
              have h2 := (qSub_lt_sub_iff (a ⟨k, by omega⟩) x (a ⟨k + 1, by omega⟩)).mpr hx2
              have h3 := (qMul_pos_lt_iff hslope _ _).mpr h2
              have h4 := (qAdd_lt_add_left_iff (b ⟨k, by omega⟩) _ _).mpr h3
              rw [qAffine_at_right hak] at h4; exact h4
            have hge : ¬ qLt (qAdd (b ⟨k + 1, by omega⟩) (qSub y (a ⟨k + 1, by omega⟩)))
                (b ⟨k + 1, by omega⟩) := by
              intro hlt
              have := (qSub_lt_sub_iff _ _ _).mp ((qAdd_lt_add_left_iff (b ⟨k + 1, by omega⟩)
                (qSub y (a ⟨k + 1, by omega⟩)) (qSub (a ⟨k + 1, by omega⟩) (a ⟨k + 1, by omega⟩))).mp
                (by rw [qAdd_sub_self_right]; exact hlt))
              exact hy2 this
            rcases qOrder.trichot (b ⟨k + 1, by omega⟩) _ with hlt | heq | hgt
            · exact qOrder.trans hxlt hlt
            · rw [← heq]; exact hxlt
            · exact False.elim (hge hgt)
        · simp only [if_neg hx2]
          have hy2 : ¬ qLt y (a ⟨k + 1, by omega⟩) := fun h => hx2 (qOrder.trans hxy h)
          simp only [if_neg hy2]
          exact (qAdd_lt_add_left_iff _ _ _).mpr ((qSub_lt_sub_iff _ _ _).mpr hxy)

private theorem qPWRec_inv {m : Nat} (a b : Fin (m + 1) → Q)
    (ha : IsStrictInc qOrder a) (hb : IsStrictInc qOrder b) :
    ∀ (k : Nat) (hk : k ≤ m) (x : Q),
      qPWRec b a (qPWRec a b x k hk) k hk = x := by
  intro k
  induction k with
  | zero =>
    intro _ x
    simp only [qPWRec]
    rw [qSub_add_cancel, qAdd_sub_cancel]
  | succ k ih =>
    intro hk x
    have hlt_ge := qPWRec_lt_of_lt a b ha hb k (by omega)
    have hak : qLt (a ⟨k, by omega⟩) (a ⟨k + 1, by omega⟩) := ha _ _ (Nat.lt_succ_self k)
    have hbk : qLt (b ⟨k, by omega⟩) (b ⟨k + 1, by omega⟩) := hb _ _ (Nat.lt_succ_self k)
    have hslope : qLt (qOfInt 0) (qDiv (qSub (b ⟨k + 1, by omega⟩) (b ⟨k, by omega⟩))
        (qSub (a ⟨k + 1, by omega⟩) (a ⟨k, by omega⟩))) :=
      qDiv_pos (qSub_pos_of_lt hbk) (qSub_pos_of_lt hak)
    by_cases h1 : qLt x (a ⟨k, by omega⟩)
    · have hstep : qPWRec a b x (k + 1) hk = qPWRec a b x k (by omega) := by
        simp only [qPWRec, if_pos h1]
      rw [hstep]
      have hlt : qLt (qPWRec a b x k (by omega)) (b ⟨k, by omega⟩) := hlt_ge.1 x h1
      simp only [qPWRec, if_pos hlt]
      exact ih (by omega) x
    · by_cases h2 : qLt x (a ⟨k + 1, by omega⟩)
      · have hstep : qPWRec a b x (k + 1) hk =
            qAdd (b ⟨k, by omega⟩) (qMul (qDiv (qSub (b ⟨k + 1, by omega⟩) (b ⟨k, by omega⟩))
              (qSub (a ⟨k + 1, by omega⟩) (a ⟨k, by omega⟩))) (qSub x (a ⟨k, by omega⟩))) := by
          simp only [qPWRec, if_neg h1, if_pos h2]
        rw [hstep]
        have hge : ¬ qLt (qAdd (b ⟨k, by omega⟩) (qMul (qDiv (qSub (b ⟨k + 1, by omega⟩) (b ⟨k, by omega⟩))
            (qSub (a ⟨k + 1, by omega⟩) (a ⟨k, by omega⟩))) (qSub x (a ⟨k, by omega⟩))))
            (b ⟨k, by omega⟩) := by
          intro hlt
          have hlt' : qLt (qAdd (b ⟨k, by omega⟩) (qMul (qDiv (qSub (b ⟨k + 1, by omega⟩) (b ⟨k, by omega⟩))
              (qSub (a ⟨k + 1, by omega⟩) (a ⟨k, by omega⟩))) (qSub x (a ⟨k, by omega⟩))))
            (qAdd (b ⟨k, by omega⟩) (qMul (qDiv (qSub (b ⟨k + 1, by omega⟩) (b ⟨k, by omega⟩))
              (qSub (a ⟨k + 1, by omega⟩) (a ⟨k, by omega⟩))) (qSub (a ⟨k, by omega⟩) (a ⟨k, by omega⟩)))) := by
            rw [qAffine_at_left x]; exact hlt
          exact h1 ((qSub_lt_sub_iff _ _ _).mp ((qMul_pos_lt_iff hslope _ _).mp
            ((qAdd_lt_add_left_iff _ _ _).mp hlt')))
        have hlt2 : qLt (qAdd (b ⟨k, by omega⟩) (qMul (qDiv (qSub (b ⟨k + 1, by omega⟩) (b ⟨k, by omega⟩))
            (qSub (a ⟨k + 1, by omega⟩) (a ⟨k, by omega⟩))) (qSub x (a ⟨k, by omega⟩))))
            (b ⟨k + 1, by omega⟩) := by
          have h3 := (qSub_lt_sub_iff (a ⟨k, by omega⟩) x (a ⟨k + 1, by omega⟩)).mpr h2
          have h4 := (qMul_pos_lt_iff hslope _ _).mpr h3
          have h5 := (qAdd_lt_add_left_iff (b ⟨k, by omega⟩) _ _).mpr h4
          rw [qAffine_at_right hak] at h5; exact h5
        simp only [qPWRec, if_neg hge, if_pos hlt2]
        exact qAffine_cancel hak hbk x
      · have hstep : qPWRec a b x (k + 1) hk =
            qAdd (b ⟨k + 1, by omega⟩) (qSub x (a ⟨k + 1, by omega⟩)) := by
          simp only [qPWRec, if_neg h1, if_neg h2]
        rw [hstep]
        have hge2 : ¬ qLt (qAdd (b ⟨k + 1, by omega⟩) (qSub x (a ⟨k + 1, by omega⟩)))
            (b ⟨k + 1, by omega⟩) := by
          intro hlt
          exact h2 ((qSub_lt_sub_iff _ _ _).mp ((qAdd_lt_add_left_iff (b ⟨k + 1, by omega⟩)
            (qSub x (a ⟨k + 1, by omega⟩)) (qSub (a ⟨k + 1, by omega⟩) (a ⟨k + 1, by omega⟩))).mp
            (by rw [qAdd_sub_self_right]; exact hlt)))
        have hge1 : ¬ qLt (qAdd (b ⟨k + 1, by omega⟩) (qSub x (a ⟨k + 1, by omega⟩)))
            (b ⟨k, by omega⟩) := fun h => hge2 (qOrder.trans h hbk)
        simp only [qPWRec, if_neg hge1, if_neg hge2]
        rw [qSub_add_cancel, qAdd_sub_cancel]

private theorem qPWRec_at {m : Nat} (a b : Fin (m + 1) → Q)
    (ha : IsStrictInc qOrder a) (hb : IsStrictInc qOrder b) :
    ∀ (k : Nat) (hk : k ≤ m) (i : Fin (m + 1)), i.val ≤ k →
      qPWRec a b (a i) k hk = b i := by
  intro k
  induction k with
  | zero =>
    intro _ i hi
    have hi0 : i = ⟨0, Nat.zero_lt_succ m⟩ := by apply Fin.ext; dsimp only; omega
    subst hi0
    simp only [qPWRec]
    exact qAdd_sub_self_right _ _
  | succ k ih =>
    intro hk i hi
    simp only [qPWRec]
    by_cases hlt : i.val < k
    · have h1 : qLt (a i) (a ⟨k, by omega⟩) := ha i ⟨k, by omega⟩ hlt
      simp only [if_pos h1]
      exact ih (by omega) i (by omega)
    · by_cases heq : i.val = k
      · have hlt_k : k < m + 1 := by omega
        have hi' : i = ⟨k, hlt_k⟩ := Fin.ext heq
        rw [hi']
        have h1 : ¬ qLt (a ⟨k, hlt_k⟩) (a ⟨k, hlt_k⟩) := qOrder.irrefl _
        have h2 : qLt (a ⟨k, hlt_k⟩) (a ⟨k + 1, by omega⟩) := ha _ _ (Nat.lt_succ_self k)
        simp only [if_neg h1, if_pos h2]
        exact qAffine_at_left (a ⟨k, hlt_k⟩)
      · have hlt_k1 : k + 1 < m + 1 := by omega
        have hi' : i = ⟨k + 1, hlt_k1⟩ := by apply Fin.ext; dsimp only; omega
        rw [hi']
        have h1 : ¬ qLt (a ⟨k + 1, hlt_k1⟩) (a ⟨k, by omega⟩) :=
          fun h => qOrder.irrefl _ (qOrder.trans (ha ⟨k, by omega⟩ ⟨k + 1, hlt_k1⟩ (Nat.lt_succ_self k)) h)
        have h2 : ¬ qLt (a ⟨k + 1, hlt_k1⟩) (a ⟨k + 1, hlt_k1⟩) := qOrder.irrefl _
        simp only [if_neg h1, if_neg h2]
        exact qAdd_sub_self_right _ _

-- Language L₀: one binary function symbol, one binary relation symbol `ltRel`
private def L0 : FOLang where
  Func := fun k => if k = 2 then Unit else Empty
  Rel := fun k => if k = 2 then Unit else Empty
  ltRel := ()

private def f0Sym : L0.Func 2 := ()

private def t0 : Term L0 2 :=
  .app f0Sym (fun i => .var i)

-- Structure M₀ on Q ⊕ (Q × Q)
private noncomputable def qMax (x y : Q) : Q :=
  letI := Classical.propDecidable
  if qLt x y then y else x

private noncomputable def qMin (x y : Q) : Q :=
  letI := Classical.propDecidable
  if qLt x y then x else y

private def domLeft : Q ⊕ (Q × Q) → Q
  | .inl x => x
  | .inr (x, _) => x

private def domRight : Q ⊕ (Q × Q) → Q
  | .inl y => y
  | .inr (_, y) => y

private def m0Lt : Q ⊕ (Q × Q) → Q ⊕ (Q × Q) → Prop
  | .inr _, .inl _ => True
  | .inl x, .inl y => qLt x y
  | .inr (x₁, y₁), .inr (x₂, y₂) =>
    qLt (qMax x₁ y₁) (qMax x₂ y₂) ∨ (qMax x₁ y₁ = qMax x₂ y₂ ∧ qLt (qMin x₂ y₂) (qMin x₁ y₁))
  | .inl _, .inr _ => False

private def M0 : Structure L0 where
  Dom := Q ⊕ (Q × Q)
  interpFunc := fun {k} f args =>
    match k, f with
    | 2, () =>
      let a := args ⟨0, by decide⟩
      let b := args ⟨1, by decide⟩
      Sum.inr (domLeft a, domRight b)
    | 0, f | 1, f | _ + 3, f => Empty.elim f
  interpRel := fun {k} r args =>
    match k, r with
    | 2, () => m0Lt (args ⟨0, by decide⟩) (args ⟨1, by decide⟩)
    | 0, r | 1, r | _ + 3, r => Empty.elim r

-- Automorphism of M₀ induced by any order-automorphism π of Q
private def liftAut (π : Q → Q) : M0.Dom → M0.Dom
  | .inl x => .inl (π x)
  | .inr (x, y) => .inr (π x, π y)

private theorem liftAut_evalTerm (π : Q → Q) {n : Nat} (env : Fin n → M0.Dom) (t : Term L0 n) :
    evalTerm M0 (fun i => liftAut π (env i)) t = liftAut π (evalTerm M0 env t) := by
  induction t with
  | var i => rfl
  | @app k f args ih =>
    match k, f with
    | 2, () =>
      change Sum.inr (domLeft (evalTerm M0 (fun i => liftAut π (env i)) (args ⟨0, by decide⟩)),
                      domRight (evalTerm M0 (fun i => liftAut π (env i)) (args ⟨1, by decide⟩))) =
        liftAut π (Sum.inr (domLeft (evalTerm M0 env (args ⟨0, by decide⟩)),
                            domRight (evalTerm M0 env (args ⟨1, by decide⟩))))
      rw [ih ⟨0, by decide⟩, ih ⟨1, by decide⟩]
      cases evalTerm M0 env (args ⟨0, by decide⟩) <;>
        cases evalTerm M0 env (args ⟨1, by decide⟩) <;> rfl
    | 0, f | 1, f | _ + 3, f => exact Empty.elim f

private theorem liftAut_satisfies (π πInv : Q → Q)
    (hinv1 : ∀ x, πInv (π x) = x) (hinv2 : ∀ y, π (πInv y) = y)
    (hmono : ∀ x y, qLt x y → qLt (π x) (π y))
    (hmonoInv : ∀ x y, qLt x y → qLt (πInv x) (πInv y)) :
    ∀ {n : Nat} (φ : Formula L0 n) (env : Fin n → M0.Dom),
      Satisfies M0 (fun i => liftAut π (env i)) φ ↔ Satisfies M0 env φ := by
  have hlt_iff : ∀ x y, qLt (π x) (π y) ↔ qLt x y := fun x y =>
    ⟨fun h => by have := hmonoInv _ _ h; rwa [hinv1, hinv1] at this, hmono x y⟩
  have hinj : ∀ x y, π x = π y → x = y := fun x y h => by
    have := congrArg πInv h; rwa [hinv1, hinv1] at this
  have hlift_inj : ∀ x y, liftAut π x = liftAut π y → x = y := by
    intro x y h
    cases x <;> cases y <;> simp only [liftAut] at h
    · exact congrArg Sum.inl (hinj _ _ (Sum.inl.inj h))
    · cases h
    · cases h
    · have hp := Sum.inr.inj h
      exact congrArg Sum.inr (Prod.ext (hinj _ _ (congrArg Prod.fst hp)) (hinj _ _ (congrArg Prod.snd hp)))
  have hmax : ∀ x y, qMax (π x) (π y) = π (qMax x y) := by
    intro x y; simp only [qMax]
    by_cases h : qLt x y
    · simp [(hlt_iff x y).mpr h, h]
    · simp [mt (hlt_iff x y).mp h, h]
  have hmin : ∀ x y, qMin (π x) (π y) = π (qMin x y) := by
    intro x y; simp only [qMin]
    by_cases h : qLt x y
    · simp [(hlt_iff x y).mpr h, h]
    · simp [mt (hlt_iff x y).mp h, h]
  have hm0lt : ∀ x y, m0Lt (liftAut π x) (liftAut π y) ↔ m0Lt x y := by
    intro x y
    cases x with
    | inl a =>
      cases y with
      | inl b => exact hlt_iff a b
      | inr _ => exact Iff.rfl
    | inr p =>
      cases y with
      | inl _ => exact Iff.rfl
      | inr q =>
        simp only [liftAut, m0Lt, hmax, hmin, hlt_iff]
        exact ⟨fun h => h.elim Or.inl (fun ⟨heq, hlt⟩ => Or.inr ⟨hinj _ _ heq, hlt⟩),
               fun h => h.elim Or.inl (fun ⟨heq, hlt⟩ => Or.inr ⟨congrArg π heq, hlt⟩)⟩
  intro n φ
  induction φ with
  | eq t₁ t₂ =>
    intro env
    simp only [Satisfies, liftAut_evalTerm]
    exact ⟨hlift_inj _ _, congrArg (liftAut π)⟩
  | @rel _ k r args =>
    intro env
    match k, r with
    | 2, () =>
      change m0Lt (evalTerm M0 (fun i => liftAut π (env i)) (args ⟨0, by decide⟩))
                  (evalTerm M0 (fun i => liftAut π (env i)) (args ⟨1, by decide⟩)) ↔
             m0Lt (evalTerm M0 env (args ⟨0, by decide⟩))
                  (evalTerm M0 env (args ⟨1, by decide⟩))
      rw [liftAut_evalTerm, liftAut_evalTerm]
      exact hm0lt _ _
    | 0, r | 1, r | _ + 3, r => exact Empty.elim r
  | bot => intro _; exact Iff.rfl
  | imp φ ψ ih1 ih2 =>
    intro env; simp only [Satisfies]; rw [ih1 env, ih2 env]
  | all φ ih =>
    intro env
    simp only [Satisfies]
    constructor
    · intro h x
      have h1 := h (liftAut π x)
      have heq : consEnv (liftAut π x) (fun i => liftAut π (env i)) =
          fun i => liftAut π (consEnv x env i) := by
        funext i; by_cases h0 : i.val = 0 <;> simp [consEnv, h0]
      rw [heq] at h1
      exact (ih (consEnv x env)).mp h1
    · intro h y
      have hy : y = liftAut π (liftAut πInv y) := by
        cases y with
        | inl a => simp [liftAut, hinv2]; rfl
        | inr p => cases p; simp [liftAut, hinv2]; rfl
      rw [hy]
      have heq : consEnv (liftAut π (liftAut πInv y)) (fun i => liftAut π (env i)) =
          fun i => liftAut π (consEnv (liftAut πInv y) env i) := by
        funext i; by_cases h0 : i.val = 0 <;> simp [consEnv, h0]
      rw [heq]
      exact (ih (consEnv (liftAut πInv y) env)).mpr (h (liftAut πInv y))

private def B0 : EMBlueprint L0 where
  witness := M0
  indOrd := qOrder
  seq := fun n => qOfInt (Int.ofNat n)
  seq_strict := fun i j hij => by
    change Int.ofNat i * 1 < Int.ofNat j * 1
    rw [Int.mul_one, Int.mul_one]
    exact Int.ofNat_lt.mpr hij
  indMap := Sum.inl
  isIndisc := by
    refine ⟨fun x y hxy => hxy, ?_⟩
    intro n φ a b ha hb
    cases n with
    | zero =>
      have heq : a = b := funext fun i => Fin.elim0 i
      subst heq
      exact Iff.rfl
    | succ m =>
      let π := qAut a b
      let πInv := qAut b a
      have h1 : ∀ x, πInv (π x) = x := qPWRec_inv a b ha hb m (Nat.le_refl m)
      have h2 : ∀ y, π (πInv y) = y := qPWRec_inv b a hb ha m (Nat.le_refl m)
      have hm1 := (qPWRec_lt_of_lt a b ha hb m (Nat.le_refl m)).2.2
      have hm2 := (qPWRec_lt_of_lt b a hb ha m (Nat.le_refl m)).2.2
      have hiff := liftAut_satisfies π πInv h1 h2 hm1 hm2 φ (fun i => Sum.inl (a i))
      have heq : (fun i : Fin (m + 1) => liftAut π (Sum.inl (a i))) = fun i => Sum.inl (b i) := by
        funext i
        simp only [liftAut]
        congr 1
        exact qPWRec_at a b ha hb m (Nat.le_refl m) i (Nat.le_of_lt_succ i.isLt)
      rw [heq] at hiff
      exact hiff.symm

-- Evaluate any L0-term syntactically to either var i or pair (leftVar, rightVar)
private def termLeftVar {n : Nat} : Term L0 n → Fin n
  | .var i => i
  | @Term.app _ _ k f args =>
    match k, f with
    | 2, () => termLeftVar (args ⟨0, by decide⟩)
    | 0, f | 1, f | _ + 3, f => Empty.elim f

private def termRightVar {n : Nat} : Term L0 n → Fin n
  | .var i => i
  | @Term.app _ _ k f args =>
    match k, f with
    | 2, () => termRightVar (args ⟨1, by decide⟩)
    | 0, f | 1, f | _ + 3, f => Empty.elim f

private def termIsVar {n : Nat} : Term L0 n → Bool
  | .var _ => true
  | .app _ _ => false

private theorem evalTerm_M0 {n : Nat} (env : Fin n → Q) (t : Term L0 n) :
    evalTerm M0 (fun i => Sum.inl (env i)) t =
    if termIsVar t then Sum.inl (env (termLeftVar t))
    else Sum.inr (env (termLeftVar t), env (termRightVar t)) := by
  induction t with
  | var i => rfl
  | @app k f args ih =>
    match k, f with
    | 2, () =>
      change Sum.inr (domLeft (evalTerm M0 (fun i => Sum.inl (env i)) (args ⟨0, by decide⟩)),
                      domRight (evalTerm M0 (fun i => Sum.inl (env i)) (args ⟨1, by decide⟩))) =
        Sum.inr (env (termLeftVar (args ⟨0, by decide⟩)), env (termRightVar (args ⟨1, by decide⟩)))
      rw [ih ⟨0, by decide⟩, ih ⟨1, by decide⟩]
      cases h0 : args ⟨0, by decide⟩ <;> cases h1 : args ⟨1, by decide⟩ <;>
        simp [termIsVar, termLeftVar, termRightVar, domLeft, domRight]
    | 0, f | 1, f | _ + 3, f => exact Empty.elim f

private theorem termLeftVar_rename {n m : Nat} (σ : Fin n → Fin m) (t : Term L0 n) :
    termLeftVar (renameTerm σ t) = σ (termLeftVar t) := by
  induction t with
  | var i => rfl
  | @app k f args ih =>
    match k, f with
    | 2, () => exact ih ⟨0, by decide⟩
    | 0, f | 1, f | _ + 3, f => exact Empty.elim f

private theorem termRightVar_rename {n m : Nat} (σ : Fin n → Fin m) (t : Term L0 n) :
    termRightVar (renameTerm σ t) = σ (termRightVar t) := by
  induction t with
  | var i => rfl
  | @app k f args ih =>
    match k, f with
    | 2, () => exact ih ⟨1, by decide⟩
    | 0, f | 1, f | _ + 3, f => exact Empty.elim f

private theorem termIsVar_rename {n m : Nat} (σ : Fin n → Fin m) (t : Term L0 n) :
    termIsVar (renameTerm σ t) = termIsVar t := by
  cases t <;> rfl

-- Measure on PreElem L0 NatOrder into (Bool, Nat, Nat) showing WellFounded (emLt B0 NatOrder)
private def natRank (p : PreElem L0 NatOrder) : Bool × Nat × Nat :=
  if termIsVar p.term then
    (true, (p.tuple (termLeftVar p.term) : Nat), 0)
  else
    let a : Nat := p.tuple (termLeftVar p.term)
    let b : Nat := p.tuple (termRightVar p.term)
    (false, max a b, max a b - min a b)

private def tripleLt (x y : Bool × Nat × Nat) : Prop :=
  (x.1 = false ∧ y.1 = true) ∨
  (x.1 = y.1 ∧ (x.2.1 < y.2.1 ∨ (x.2.1 = y.2.1 ∧ x.2.2 < y.2.2)))

private theorem tripleLt_wf : WellFounded tripleLt := by
  have haux : ∀ (b : Bool) (m n : Nat), Acc tripleLt (b, m, n) := by
    intro b
    have hstep : ∀ (b : Bool) (hprev : ∀ b' m' n', (b' = false ∧ b = true) → Acc tripleLt (b', m', n')),
        ∀ m n, Acc tripleLt (b, m, n) := by
      intro b hprev m
      induction m using Nat.strongRecOn with
      | ind m ihm =>
        intro n
        induction n using Nat.strongRecOn with
        | ind n ihn =>
          refine Acc.intro (b, m, n) fun ⟨b', m', n'⟩ h => ?_
          rcases h with ⟨h1, h2⟩ | ⟨heq, hlt | ⟨heq2, hlt2⟩⟩
          · exact hprev b' m' n' ⟨h1, h2⟩
          · dsimp only at heq hlt; subst heq; exact ihm m' hlt n'
          · dsimp only at heq heq2 hlt2; subst heq; subst heq2; exact ihn n' hlt2
    cases b with
    | false => exact hstep false (fun _ _ _ h => False.elim (Bool.noConfusion h.2))
    | true =>
      have hfalse := hstep false (fun _ _ _ h => False.elim (Bool.noConfusion h.2))
      exact hstep true (fun b' m' n' h => by rw [h.1]; exact hfalse m' n')
  exact WellFounded.intro fun ⟨b, m, n⟩ => haux b m n

private theorem qOfInt_lt_iff (a b : Nat) :
    qLt (qOfInt (Int.ofNat a)) (qOfInt (Int.ofNat b)) ↔ a < b := by
  change Int.ofNat a * 1 < Int.ofNat b * 1 ↔ a < b
  rw [Int.mul_one, Int.mul_one]
  exact Int.ofNat_lt

private theorem qOfInt_inj {a b : Nat} (h : qOfInt (Int.ofNat a) = qOfInt (Int.ofNat b)) : a = b := by
  have h1 : Int.ofNat a * 1 = Int.ofNat b * 1 := Quotient.exact h
  rw [Int.mul_one, Int.mul_one] at h1
  exact Int.ofNat.inj h1

private theorem qMax_nat (a b : Nat) :
    qMax (qOfInt (Int.ofNat a)) (qOfInt (Int.ofNat b)) = qOfInt (Int.ofNat (max a b)) := by
  simp only [qMax]
  by_cases h : a < b
  · have hq : qLt (qOfInt (Int.ofNat a)) (qOfInt (Int.ofNat b)) := (qOfInt_lt_iff a b).mpr h
    rw [if_pos hq, Nat.max_eq_right (Nat.le_of_lt h)]
  · have hq : ¬ qLt (qOfInt (Int.ofNat a)) (qOfInt (Int.ofNat b)) := mt (qOfInt_lt_iff a b).mp h
    rw [if_neg hq, Nat.max_eq_left (Nat.le_of_not_lt h)]

private theorem qMin_nat (a b : Nat) :
    qMin (qOfInt (Int.ofNat a)) (qOfInt (Int.ofNat b)) = qOfInt (Int.ofNat (min a b)) := by
  simp only [qMin]
  by_cases h : a < b
  · have hq : qLt (qOfInt (Int.ofNat a)) (qOfInt (Int.ofNat b)) := (qOfInt_lt_iff a b).mpr h
    rw [if_pos hq, Nat.min_eq_left (Nat.le_of_lt h)]
  · have hq : ¬ qLt (qOfInt (Int.ofNat a)) (qOfInt (Int.ofNat b)) := mt (qOfInt_lt_iff a b).mp h
    rw [if_neg hq, Nat.min_eq_right (Nat.le_of_not_lt h)]

private theorem part2_wf_nat : WellFounded (emLt B0 NatOrder) := by
  apply Subrelation.wf (r := InvImage tripleLt natRank)
  · intro p₁ p₂ h
    rcases h with ⟨m, c, hinc, σ₁, σ₂, h₁, h₂, hholds⟩
    let c' : Fin m → Nat := c
    have hc_lt : ∀ i j : Fin m, c' i < c' j ↔ i.val < j.val := by
      intro i j
      constructor
      · intro hlt
        rcases Nat.lt_trichotomy i.val j.val with h | heq | hgt
        · exact h
        · have : i = j := Fin.ext heq; subst this; omega
        · have : c' j < c' i := hinc j i hgt; omega
      · exact hinc i j
    have hmax_c : ∀ i j : Fin m, max (c' i) (c' j) = c' ⟨max i.val j.val, by omega⟩ := by
      intro i j
      by_cases h : i.val < j.val
      · have hc : c' i < c' j := hinc i j h
        rw [Nat.max_eq_right (Nat.le_of_lt hc)]
        congr 1; exact Fin.ext (Nat.max_eq_right (Nat.le_of_lt h)).symm
      · have hle : j.val ≤ i.val := by omega
        have hc : c' j ≤ c' i := by
          rcases Nat.eq_or_lt_of_le hle with heq | hlt
          · have : j = i := Fin.ext heq; rw [this]; exact Nat.le_refl _
          · exact Nat.le_of_lt (hinc j i hlt)
        rw [Nat.max_eq_left hc]
        congr 1; exact Fin.ext (Nat.max_eq_left hle).symm
    have hmin_c : ∀ i j : Fin m, min (c' i) (c' j) = c' ⟨min i.val j.val, by omega⟩ := by
      intro i j
      by_cases h : i.val < j.val
      · have hc : c' i < c' j := hinc i j h
        rw [Nat.min_eq_left (Nat.le_of_lt hc)]
        congr 1; exact Fin.ext (Nat.min_eq_left (Nat.le_of_lt h)).symm
      · have hle : j.val ≤ i.val := by omega
        have hc : c' j ≤ c' i := by
          rcases Nat.eq_or_lt_of_le hle with heq | hlt
          · have : j = i := Fin.ext heq; rw [this]; exact Nat.le_refl _
          · exact Nat.le_of_lt (hinc j i hlt)
        rw [Nat.min_eq_right hc]
        congr 1; exact Fin.ext (Nat.min_eq_right hle).symm
    change m0Lt (evalTerm M0 (fun i => Sum.inl (qOfInt (Int.ofNat i.val))) (renameTerm σ₁ p₁.term))
                (evalTerm M0 (fun i => Sum.inl (qOfInt (Int.ofNat i.val))) (renameTerm σ₂ p₂.term)) at hholds
    rw [evalTerm_M0, evalTerm_M0, termIsVar_rename, termIsVar_rename,
      termLeftVar_rename, termLeftVar_rename, termRightVar_rename, termRightVar_rename] at hholds
    simp only [InvImage, natRank, tripleLt]
    have hl1 : c' (σ₁ (termLeftVar p₁.term)) = p₁.tuple (termLeftVar p₁.term) := h₁ _
    have hr1 : c' (σ₁ (termRightVar p₁.term)) = p₁.tuple (termRightVar p₁.term) := h₁ _
    have hl2 : c' (σ₂ (termLeftVar p₂.term)) = p₂.tuple (termLeftVar p₂.term) := h₂ _
    have hr2 : c' (σ₂ (termRightVar p₂.term)) = p₂.tuple (termRightVar p₂.term) := h₂ _
    cases hv1 : termIsVar p₁.term <;> cases hv2 : termIsVar p₂.term <;>
      simp only [hv1, hv2, Bool.false_eq_true, ↓reduceIte] at hholds ⊢
    · -- both false (inr, inr)
      simp only [m0Lt, qMax_nat, qMin_nat, qOfInt_lt_iff] at hholds
      right; refine ⟨trivial, ?_⟩
      rw [← hl1, ← hr1, ← hl2, ← hr2, hmax_c, hmax_c, hmin_c, hmin_c]
      rcases hholds with hlt | ⟨heq, hlt⟩
      · left; exact (hc_lt _ _).mpr hlt
      · right
        have heq' := qOfInt_inj heq
        have hfin : (⟨max (σ₁ (termLeftVar p₁.term)).val (σ₁ (termRightVar p₁.term)).val, by omega⟩ : Fin m) =
            ⟨max (σ₂ (termLeftVar p₂.term)).val (σ₂ (termRightVar p₂.term)).val, by omega⟩ := Fin.ext heq'
        refine ⟨congrArg c' hfin, ?_⟩
        have hmin_lt : c' ⟨min (σ₂ (termLeftVar p₂.term)).val (σ₂ (termRightVar p₂.term)).val, by omega⟩ <
            c' ⟨min (σ₁ (termLeftVar p₁.term)).val (σ₁ (termRightVar p₁.term)).val, by omega⟩ :=
          (hc_lt _ _).mpr hlt
        have hle1 : c' ⟨min (σ₁ (termLeftVar p₁.term)).val (σ₁ (termRightVar p₁.term)).val, by omega⟩ ≤
            c' ⟨max (σ₁ (termLeftVar p₁.term)).val (σ₁ (termRightVar p₁.term)).val, by omega⟩ := by
          rw [← hmin_c, ← hmax_c]; omega
        rw [hfin] at hle1 ⊢
        omega
    · -- false, true
      left; exact ⟨trivial, trivial⟩
    · -- true, false
      exact False.elim hholds
    · -- both true (inl, inl)
      simp only [m0Lt, qOfInt_lt_iff] at hholds
      right; refine ⟨trivial, Or.inl ?_⟩
      rw [← hl1, ← hl2]
      exact (hc_lt _ _).mpr hholds
  · exact InvImage.wf natRank tripleLt_wf

private theorem part2_not_wf_omegaPlusOne : ¬ WellFounded (emLt B0 OmegaPlusOne) := by
  intro hwf
  let f : Nat → PreElem L0 OmegaPlusOne :=
    fun n => emEval2 OmegaPlusOne t0 (some n) none trivial
  apply wf_no_desc hwf f
  intro n
  -- Witness with m = 3, c = [some n, some (n + 1), none]
  let c : Fin 3 → Option Nat := fun i =>
    match i with | ⟨0, _⟩ => some n | ⟨1, _⟩ => some (n + 1) | ⟨2, _⟩ => none
  have hinc : IsStrictInc OmegaPlusOne c := by
    intro i j hij
    match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => exact Nat.lt_succ_self n
    | ⟨0, _⟩, ⟨2, _⟩ => trivial
    | ⟨1, _⟩, ⟨2, _⟩ => trivial
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ =>
      dsimp only at hij; omega
  let σ₁ : Fin 2 → Fin 3 := fun i => if i.val = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩
  let σ₂ : Fin 2 → Fin 3 := fun i => if i.val = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩
  refine ⟨3, c, hinc, σ₁, σ₂, ?_, ?_, ?_⟩
  · intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  · intro j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  · change m0Lt (Sum.inr (qOfInt (Int.ofNat 1), qOfInt (Int.ofNat 2)))
                (Sum.inr (qOfInt (Int.ofNat 0), qOfInt (Int.ofNat 2)))
    simp only [m0Lt, qMax_nat, qMin_nat, qOfInt_lt_iff]
    right
    exact ⟨rfl, Nat.zero_lt_one⟩

private theorem part2_not_wf_uncountable (I : LinOrd) (hI : IsUncountableWellOrder I) :
    ¬ WellFounded (emLt B0 I) := by
  intro hwf
  have hsome : ∀ n : Nat, Acc OmegaPlusOne.lt (some n) := by
    intro n
    induction n with
    | zero => exact Acc.intro (some 0) fun y hy => by cases y <;> simp [OmegaPlusOne, omegaPlusOneLt] at hy
    | succ n ih =>
      exact Acc.intro (some (n + 1)) fun y hy => by
        cases y with
        | none => exact False.elim hy
        | some m =>
          have hlt : m < n + 1 := hy
          rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hm
          · exact ih
          · exact Acc.inv ih hm
  have hOwf : IsWellOrder OmegaPlusOne := by
    apply WellFounded.intro
    intro x
    cases x with
    | some n => exact hsome n
    | none =>
      exact Acc.intro none fun y hy => by
        cases y with
        | none => exact False.elim hy
        | some m => exact hsome m
  exact part2_not_wf_omegaPlusOne (part1_silver_wf L0 B0 I hI hwf OmegaPlusOne hOwf)

private theorem part2_t0_lt (γ δ : Nat) (h : NatOrder.lt γ δ) :
    emLt B0 NatOrder (emEval2 NatOrder t0 γ δ h) (emIndisc L0 NatOrder γ) := by
  let c : Fin 2 → Nat := fun i => if i.val = 0 then γ else δ
  have hinc : IsStrictInc NatOrder c := by
    intro i j hij
    match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => exact h
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => dsimp only at hij; omega
  refine ⟨2, c, hinc, id, fun _ => ⟨0, by decide⟩, fun i => rfl, fun j => rfl, ?_⟩
  change m0Lt (Sum.inr (qOfInt (Int.ofNat 0), qOfInt (Int.ofNat 1)))
              (Sum.inl (qOfInt (Int.ofNat 0)))
  trivial

private theorem part2_t0_ne (γ δ₁ δ₂ : Nat) (h₁ : NatOrder.lt γ δ₁) (h₂ : NatOrder.lt γ δ₂)
    (h12 : NatOrder.lt δ₁ δ₂) :
    ¬ emEqv B0 NatOrder (emEval2 NatOrder t0 γ δ₁ h₁) (emEval2 NatOrder t0 γ δ₂ h₂) := by
  rintro ⟨m, c, hinc, σ₁, σ₂, hc₁, hc₂, hholds⟩
  change Sum.inr (qOfInt (Int.ofNat (σ₁ ⟨0, Nat.zero_lt_two⟩).val), qOfInt (Int.ofNat (σ₁ ⟨1, Nat.one_lt_two⟩).val)) =
         Sum.inr (qOfInt (Int.ofNat (σ₂ ⟨0, Nat.zero_lt_two⟩).val), qOfInt (Int.ofNat (σ₂ ⟨1, Nat.one_lt_two⟩).val)) at hholds
  have hp := Prod.ext_iff.mp (Sum.inr.inj hholds)
  have heq := qOfInt_inj hp.2
  have hfin : σ₁ ⟨1, Nat.one_lt_two⟩ = σ₂ ⟨1, Nat.one_lt_two⟩ := Fin.ext heq
  have h1 : c (σ₁ ⟨1, Nat.one_lt_two⟩) = δ₁ := hc₁ ⟨1, Nat.one_lt_two⟩
  have h2 : c (σ₂ ⟨1, Nat.one_lt_two⟩) = δ₂ := hc₂ ⟨1, Nat.one_lt_two⟩
  have hEq : δ₁ = δ₂ := h1.symm.trans ((congrArg c hfin).trans h2)
  have hlt : δ₁ < δ₂ := h12
  omega

end OMA.S_mo_377207

theorem OMA.solution : type_of% @OMA.S_mo_377207.main :=
  ⟨OMA.S_mo_377207.part1_silver_wf,
   ⟨OMA.S_mo_377207.L0, OMA.S_mo_377207.B0, OMA.S_mo_377207.t0,
    OMA.S_mo_377207.part2_wf_nat,
    OMA.S_mo_377207.part2_not_wf_omegaPlusOne,
    OMA.S_mo_377207.part2_not_wf_uncountable,
    OMA.S_mo_377207.part2_t0_lt,
    OMA.S_mo_377207.part2_t0_ne⟩,
   OMA.S_mo_377207.part3_remarkability⟩
