import OMAReductions.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1

/-!
Reduces `Erdos78.erdos_78.variants.li.R1.H1.R1.H1.R1.H1.R1.H1` (a Cobham `PolyFn`
two-source sumset disperser) to:
- `H1`: existence of a sumset disperser in an enriched bitvector-algebra
  (adding `const`, `head`, `reverse`, `halfTake`, `halfDrop`, `halfXor`, `halfAnd`,
  `parity`, `takeLen`, `dropLen`, `cond` on top of Cobham's class), and
- `H2`: every derived bitvector combinator belongs to Cobham's base class.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Filter Finset BitstringEncoding

/-- Explicit two-source sumset disperser in the enriched bitvector algebra. -/
def H1 : Prop :=
  ∃ D : ℕ, ∃ G : List Bool → List Bool,
    (∀ P : (List Bool → List Bool) → Prop,
      P (fun x => x) →
      P (fun _ => []) →
      (∀ b : Bool, P (fun x => b :: x)) →
      P List.tail →
      P delimit →
      P (fun x => (undelimit x).elim [] Prod.fst) →
      P (fun x => (undelimit x).elim [] Prod.snd) →
      P (fun x => List.replicate (x.length * x.length) false) →
      (∀ l : List Bool, P (fun _ => l)) →
      P (fun x => [x.headD false]) →
      P List.reverse →
      P (fun x => x.take (x.length / 2)) →
      P (fun x => x.drop (x.length / 2)) →
      P (fun x => List.zipWith xor (x.take (x.length / 2)) (x.drop (x.length / 2))) →
      P (fun x => List.zipWith and (x.take (x.length / 2)) (x.drop (x.length / 2))) →
      P (fun x => [x.foldl xor false]) →
      (∀ f b, P f → P b → P (fun x => (f x).take (b x).length)) →
      (∀ f b, P f → P b → P (fun x => (f x).drop (b x).length)) →
      (∀ c t e, P c → P t → P e → P (fun x => if (c x).headD false then t x else e x)) →
      (∀ g f, P g → P f → P (fun x => g (f x))) →
      (∀ f g, P f → P g → P (fun x => f x ++ g x)) →
      (∀ t e, P t → P e → P (fun x => if x.headD false then t x else e x)) →
      (∀ base step bound, P base → P step → P bound →
        P (fun x => x.foldr (fun b acc =>
          (step (b :: delimit acc ++ x)).take (bound x).length)
          ((base x).take (bound x).length))) →
      P G) ∧
    ∀ᶠ w : ℕ in atTop, ∀ A B : Finset (List Bool),
      (∀ x ∈ A, x.length = w) → (∀ y ∈ B, y.length = w) →
      w ^ D ≤ A.card → w ^ D ≤ B.card →
      ∀ c : Bool, ∃ x ∈ A, ∃ y ∈ B, (G (List.zipWith xor x y)).headD false = c

/-- Every derived bitvector combinator belongs to Cobham's base class. -/
def H2 : Prop :=
  let InPolyFn (G : List Bool → List Bool) : Prop :=
    ∀ P : (List Bool → List Bool) → Prop,
      P (fun x => x) →
      P (fun _ => []) →
      (∀ b : Bool, P (fun x => b :: x)) →
      P List.tail →
      P delimit →
      P (fun x => (undelimit x).elim [] Prod.fst) →
      P (fun x => (undelimit x).elim [] Prod.snd) →
      P (fun x => List.replicate (x.length * x.length) false) →
      (∀ g f, P g → P f → P (fun x => g (f x))) →
      (∀ f g, P f → P g → P (fun x => f x ++ g x)) →
      (∀ t e, P t → P e → P (fun x => if x.headD false then t x else e x)) →
      (∀ base step bound, P base → P step → P bound →
        P (fun x => x.foldr (fun b acc =>
          (step (b :: delimit acc ++ x)).take (bound x).length)
          ((base x).take (bound x).length))) →
      P G
  (∀ l : List Bool, InPolyFn (fun _ => l)) ∧
  InPolyFn (fun x => [x.headD false]) ∧
  InPolyFn List.reverse ∧
  InPolyFn (fun x => x.take (x.length / 2)) ∧
  InPolyFn (fun x => x.drop (x.length / 2)) ∧
  InPolyFn (fun x => List.zipWith xor (x.take (x.length / 2)) (x.drop (x.length / 2))) ∧
  InPolyFn (fun x => List.zipWith and (x.take (x.length / 2)) (x.drop (x.length / 2))) ∧
  InPolyFn (fun x => [x.foldl xor false]) ∧
  (∀ f b, InPolyFn f → InPolyFn b → InPolyFn (fun x => (f x).take (b x).length)) ∧
  (∀ f b, InPolyFn f → InPolyFn b → InPolyFn (fun x => (f x).drop (b x).length)) ∧
  (∀ c t e, InPolyFn c → InPolyFn t → InPolyFn e →
    InPolyFn (fun x => if (c x).headD false then t x else e x))

theorem main : H1 → H2 → OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨D, G, hG, hdisp⟩
    ⟨hconst, hhead, hrev, hht, hhd, hxor, hand, hpar, htake, hdrop, hcond⟩
  let InPolyFn (F : List Bool → List Bool) : Prop :=
    ∀ P : (List Bool → List Bool) → Prop,
      P (fun x => x) →
      P (fun _ => []) →
      (∀ b : Bool, P (fun x => b :: x)) →
      P List.tail →
      P delimit →
      P (fun x => (undelimit x).elim [] Prod.fst) →
      P (fun x => (undelimit x).elim [] Prod.snd) →
      P (fun x => List.replicate (x.length * x.length) false) →
      (∀ g f, P g → P f → P (fun x => g (f x))) →
      (∀ f g, P f → P g → P (fun x => f x ++ g x)) →
      (∀ t e, P t → P e → P (fun x => if x.headD false then t x else e x)) →
      (∀ base step bound, P base → P step → P bound →
        P (fun x => x.foldr (fun b acc =>
          (step (b :: delimit acc ++ x)).take (bound x).length)
          ((base x).take (bound x).length))) →
      P F
  have hG_poly : InPolyFn G := hG InPolyFn
    (fun _ a _ _ _ _ _ _ _ _ _ _ _ => a)
    (fun _ _ b _ _ _ _ _ _ _ _ _ _ => b)
    (fun b _ _ _ c _ _ _ _ _ _ _ _ _ => c b)
    (fun _ _ _ _ d _ _ _ _ _ _ _ _ => d)
    (fun _ _ _ _ _ e _ _ _ _ _ _ _ => e)
    (fun _ _ _ _ _ _ f _ _ _ _ _ _ => f)
    (fun _ _ _ _ _ _ _ g _ _ _ _ _ => g)
    (fun _ _ _ _ _ _ _ _ h _ _ _ _ => h)
    hconst hhead hrev hht hhd hxor hand hpar htake hdrop hcond
    (fun g f hg hf P a b c d e u v s cmp app br rec =>
      cmp g f (hg P a b c d e u v s cmp app br rec) (hf P a b c d e u v s cmp app br rec))
    (fun f g hf hg P a b c d e u v s cmp app br rec =>
      app f g (hf P a b c d e u v s cmp app br rec) (hg P a b c d e u v s cmp app br rec))
    (fun t e' ht he P a b c d e u v s cmp app br rec =>
      br t e' (ht P a b c d e u v s cmp app br rec) (he P a b c d e u v s cmp app br rec))
    (fun base step bound hb hs hbd P a b c d e u v s cmp app br rec =>
      rec base step bound
        (hb P a b c d e u v s cmp app br rec)
        (hs P a b c d e u v s cmp app br rec)
        (hbd P a b c d e u v s cmp app br rec))
  exact ⟨D, G, hG_poly, hdisp⟩

end OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1
