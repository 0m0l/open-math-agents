import OMAReductions.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-!
Reduces `Erdos78.erdos_78.variants.li.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1` (a sumset
disperser in the enriched bitvector algebra) to:
- `H1`: existence of a sumset disperser in the full bitvector and polynomial-length
  bounded-iteration algebra (adding `replicateLen`, `mapNot`, `zipWithXor`,
  `zipWithAnd`, `anyTrue`, `allTrue`, `iterFoldr`, and `iterateN`),
- `H2`: the bitvector combinators (`replicateLen`, `mapNot`, `zipWithXor`,
  `zipWithAnd`, `anyTrue`, `allTrue`) belong to the enriched algebra, and
- `H3`: polynomial-length bounded recursion (`iterFoldr` and `iterateN`)
  belongs to the enriched algebra.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Filter Finset BitstringEncoding

/-- Explicit two-source sumset disperser in the full bitvector and
polynomial-length bounded-iteration algebra. -/
def H1 : Prop :=
  ∃ D : ℕ, ∃ G : List Bool → List Bool,
    (∀ P : (List Bool → List Bool) → Prop,
      P (fun x => x) → P (fun _ => []) → (∀ b : Bool, P (fun x => b :: x)) →
      P List.tail → P delimit →
      P (fun x => (undelimit x).elim [] Prod.fst) →
      P (fun x => (undelimit x).elim [] Prod.snd) →
      P (fun x => List.replicate (x.length * x.length) false) →
      (∀ l : List Bool, P (fun _ => l)) →
      P (fun x => [x.headD false]) → P List.reverse →
      P (fun x => x.take (x.length / 2)) → P (fun x => x.drop (x.length / 2)) →
      P (fun x => [x.foldl xor false]) →
      (∀ f b, P f → P b → P (fun x => (f x).take (b x).length)) →
      (∀ f b, P f → P b → P (fun x => (f x).drop (b x).length)) →
      (∀ c t e, P c → P t → P e → P (fun x => if (c x).headD false then t x else e x)) →
      (∀ b c, P b → P (fun x => List.replicate (b x).length c)) →
      (∀ f, P f → P (fun x => (f x).map not)) →
      (∀ f g, P f → P g → P (fun x => List.zipWith xor (f x) (g x))) →
      (∀ f g, P f → P g → P (fun x => List.zipWith and (f x) (g x))) →
      (∀ f, P f → P (fun x => [(f x).foldl or false])) →
      (∀ f, P f → P (fun x => [(f x).foldl and true])) →
      (∀ it b s bd, P it → P b → P s → P bd → P (fun x => (it x).foldr (fun c a => (s (c :: delimit a ++ x)).take (bd x).length) ((b x).take (bd x).length))) →
      (∀ n b s bd, P n → P b → P s → P bd → P (fun x => Nat.iterate (fun a => (s (delimit a ++ x)).take (bd x).length) (n x).length ((b x).take (bd x).length))) →
      (∀ g f, P g → P f → P (fun x => g (f x))) →
      (∀ f g, P f → P g → P (fun x => f x ++ g x)) →
      (∀ t e, P t → P e → P (fun x => if x.headD false then t x else e x)) →
      P G) ∧
    ∀ᶠ w : ℕ in atTop, ∀ A B : Finset (List Bool),
      (∀ x ∈ A, x.length = w) → (∀ y ∈ B, y.length = w) →
      w ^ D ≤ A.card → w ^ D ≤ B.card →
      ∀ c : Bool, ∃ x ∈ A, ∃ y ∈ B, (G (List.zipWith xor x y)).headD false = c

/-- Every bitvector combinator (`replicateLen`, `mapNot`, `zipWithXor`,
`zipWithAnd`, `anyTrue`, `allTrue`) belongs to the enriched algebra. -/
def H2 : Prop :=
  let E (F : List Bool → List Bool) : Prop :=
    ∀ P : (List Bool → List Bool) → Prop,
      P (fun x => x) → P (fun _ => []) → (∀ b : Bool, P (fun x => b :: x)) →
      P List.tail → P delimit →
      P (fun x => (undelimit x).elim [] Prod.fst) →
      P (fun x => (undelimit x).elim [] Prod.snd) →
      P (fun x => List.replicate (x.length * x.length) false) →
      (∀ l : List Bool, P (fun _ => l)) →
      P (fun x => [x.headD false]) → P List.reverse →
      P (fun x => x.take (x.length / 2)) → P (fun x => x.drop (x.length / 2)) →
      P (fun x => List.zipWith xor (x.take (x.length / 2)) (x.drop (x.length / 2))) →
      P (fun x => List.zipWith and (x.take (x.length / 2)) (x.drop (x.length / 2))) →
      P (fun x => [x.foldl xor false]) →
      (∀ f b, P f → P b → P (fun x => (f x).take (b x).length)) →
      (∀ f b, P f → P b → P (fun x => (f x).drop (b x).length)) →
      (∀ c t e, P c → P t → P e → P (fun x => if (c x).headD false then t x else e x)) →
      (∀ g f, P g → P f → P (fun x => g (f x))) →
      (∀ f g, P f → P g → P (fun x => f x ++ g x)) →
      (∀ t e, P t → P e → P (fun x => if x.headD false then t x else e x)) →
      (∀ b s bd, P b → P s → P bd → P (fun x => x.foldr (fun c a => (s (c :: delimit a ++ x)).take (bd x).length) ((b x).take (bd x).length))) →
      P F
  (∀ b (c : Bool), E b → E (fun x => List.replicate (b x).length c)) ∧
  (∀ f, E f → E (fun x => (f x).map not)) ∧
  (∀ f g, E f → E g → E (fun x => List.zipWith xor (f x) (g x))) ∧
  (∀ f g, E f → E g → E (fun x => List.zipWith and (f x) (g x))) ∧
  (∀ f, E f → E (fun x => [(f x).foldl or false])) ∧
  (∀ f, E f → E (fun x => [(f x).foldl and true]))

/-- Polynomial-length bounded recursion (`iterFoldr` and `iterateN`) belongs to
the enriched algebra. -/
def H3 : Prop :=
  let E (F : List Bool → List Bool) : Prop :=
    ∀ P : (List Bool → List Bool) → Prop,
      P (fun x => x) → P (fun _ => []) → (∀ b : Bool, P (fun x => b :: x)) →
      P List.tail → P delimit →
      P (fun x => (undelimit x).elim [] Prod.fst) →
      P (fun x => (undelimit x).elim [] Prod.snd) →
      P (fun x => List.replicate (x.length * x.length) false) →
      (∀ l : List Bool, P (fun _ => l)) →
      P (fun x => [x.headD false]) → P List.reverse →
      P (fun x => x.take (x.length / 2)) → P (fun x => x.drop (x.length / 2)) →
      P (fun x => List.zipWith xor (x.take (x.length / 2)) (x.drop (x.length / 2))) →
      P (fun x => List.zipWith and (x.take (x.length / 2)) (x.drop (x.length / 2))) →
      P (fun x => [x.foldl xor false]) →
      (∀ f b, P f → P b → P (fun x => (f x).take (b x).length)) →
      (∀ f b, P f → P b → P (fun x => (f x).drop (b x).length)) →
      (∀ c t e, P c → P t → P e → P (fun x => if (c x).headD false then t x else e x)) →
      (∀ g f, P g → P f → P (fun x => g (f x))) →
      (∀ f g, P f → P g → P (fun x => f x ++ g x)) →
      (∀ t e, P t → P e → P (fun x => if x.headD false then t x else e x)) →
      (∀ b s bd, P b → P s → P bd → P (fun x => x.foldr (fun c a => (s (c :: delimit a ++ x)).take (bd x).length) ((b x).take (bd x).length))) →
      P F
  (∀ it b s bd, E it → E b → E s → E bd →
    E (fun x => (it x).foldr (fun c a => (s (c :: delimit a ++ x)).take (bd x).length) ((b x).take (bd x).length))) ∧
  (∀ n b s bd, E n → E b → E s → E bd →
    E (fun x => Nat.iterate (fun a => (s (delimit a ++ x)).take (bd x).length) (n x).length ((b x).take (bd x).length)))

theorem main : H1 → H2 → H3 → OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨D, G, hG, hdisp⟩
    ⟨hrep, hnot, hzxor, hzand, hany, hall⟩ ⟨hfold, hiter⟩
  let E (F : List Bool → List Bool) : Prop :=
    ∀ P : (List Bool → List Bool) → Prop,
      P (fun x => x) → P (fun _ => []) → (∀ b : Bool, P (fun x => b :: x)) →
      P List.tail → P delimit →
      P (fun x => (undelimit x).elim [] Prod.fst) →
      P (fun x => (undelimit x).elim [] Prod.snd) →
      P (fun x => List.replicate (x.length * x.length) false) →
      (∀ l : List Bool, P (fun _ => l)) →
      P (fun x => [x.headD false]) → P List.reverse →
      P (fun x => x.take (x.length / 2)) → P (fun x => x.drop (x.length / 2)) →
      P (fun x => List.zipWith xor (x.take (x.length / 2)) (x.drop (x.length / 2))) →
      P (fun x => List.zipWith and (x.take (x.length / 2)) (x.drop (x.length / 2))) →
      P (fun x => [x.foldl xor false]) →
      (∀ f b, P f → P b → P (fun x => (f x).take (b x).length)) →
      (∀ f b, P f → P b → P (fun x => (f x).drop (b x).length)) →
      (∀ c t e, P c → P t → P e → P (fun x => if (c x).headD false then t x else e x)) →
      (∀ g f, P g → P f → P (fun x => g (f x))) →
      (∀ f g, P f → P g → P (fun x => f x ++ g x)) →
      (∀ t e, P t → P e → P (fun x => if x.headD false then t x else e x)) →
      (∀ b s bd, P b → P s → P bd → P (fun x => x.foldr (fun c a => (s (c :: delimit a ++ x)).take (bd x).length) ((b x).take (bd x).length))) →
      P F
  have hG_enr : E G := hG E
    (fun _ a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => a)
    (fun _ _ b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => b)
    (fun b _ _ _ c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => c b)
    (fun _ _ _ _ d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => d)
    (fun _ _ _ _ _ e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => e)
    (fun _ _ _ _ _ _ f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f)
    (fun _ _ _ _ _ _ _ g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => g)
    (fun _ _ _ _ _ _ _ _ h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => h)
    (fun l _ _ _ _ _ _ _ _ _ k _ _ _ _ _ _ _ _ _ _ _ _ _ _ => k l)
    (fun _ _ _ _ _ _ _ _ _ _ m _ _ _ _ _ _ _ _ _ _ _ _ _ => m)
    (fun _ _ _ _ _ _ _ _ _ _ _ n _ _ _ _ _ _ _ _ _ _ _ _ => n)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ o _ _ _ _ _ _ _ _ _ _ _ => o)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ p _ _ _ _ _ _ _ _ _ _ => p)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s _ _ _ _ _ _ _ => s)
    (fun f b hf hb P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec =>
      tk f b (hf P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec)
             (hb P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec))
    (fun f b hf hb P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec =>
      dr f b (hf P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec)
             (hb P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec))
    (fun c t e hc ht he P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec =>
      cnd c t e (hc P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec)
                (ht P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec)
                (he P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec))
    hrep hnot hzxor hzand hany hall hfold hiter
    (fun g f hg hf P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec =>
      cmp g f (hg P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec)
              (hf P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec))
    (fun f g hf hg P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec =>
      app f g (hf P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec)
              (hg P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec))
    (fun t e ht he P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec =>
      br t e (ht P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec)
             (he P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec))
  exact ⟨D, G, hG_enr, hdisp⟩

end OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
