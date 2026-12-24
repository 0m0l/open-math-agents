import OMAReductions.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1

/-!
Reduces the polynomial-time sumset disperser leaf
Erdos78.erdos_78.variants.li.R1.H1.R1.H1.R1.H1 to Cobham's purely algebraic
function class on bitstrings (eliminating FinTM2 state machines and explicit
polynomial time bounds from the disperser statement), together with two TM2
compilation hypotheses: H2 (base primitives, combinators, and headD output)
and H3 (bounded recursion on notation).
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1

open Filter Finset ComplexityTheory Turing BitstringEncoding

/-- Purely algebraic sumset disperser: G belongs to Cobham's polynomial-time
function algebra (generated without Turing machines) and hits both bits on
every w^D x w^D sumset. -/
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

/-- Base primitives, delimit/undelimit, squaring, composition, concatenation,
branching, and boolean head extraction preserve TM2ComputableInPolyTime. -/
def H2 : Prop :=
  Nonempty (TM2ComputableInPolyTime id id (fun x : List Bool => x)) ∧
  Nonempty (TM2ComputableInPolyTime id id (fun _ : List Bool => ([] : List Bool))) ∧
  (∀ b : Bool, Nonempty (TM2ComputableInPolyTime id id (fun x : List Bool => b :: x))) ∧
  Nonempty (TM2ComputableInPolyTime id id (List.tail : List Bool → List Bool)) ∧
  Nonempty (TM2ComputableInPolyTime id id delimit) ∧
  Nonempty (TM2ComputableInPolyTime id id (fun x : List Bool => (undelimit x).elim [] Prod.fst)) ∧
  Nonempty (TM2ComputableInPolyTime id id (fun x : List Bool => (undelimit x).elim [] Prod.snd)) ∧
  Nonempty (TM2ComputableInPolyTime id id
    (fun x : List Bool => List.replicate (x.length * x.length) false)) ∧
  (∀ g f : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime id id g) →
    Nonempty (TM2ComputableInPolyTime id id f) →
    Nonempty (TM2ComputableInPolyTime id id (fun x => g (f x)))) ∧
  (∀ f g : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime id id f) →
    Nonempty (TM2ComputableInPolyTime id id g) →
    Nonempty (TM2ComputableInPolyTime id id (fun x => f x ++ g x))) ∧
  (∀ t e : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime id id t) →
    Nonempty (TM2ComputableInPolyTime id id e) →
    Nonempty (TM2ComputableInPolyTime id id (fun x => if x.headD false then t x else e x))) ∧
  (∀ f : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime id id f) →
    Nonempty (TM2ComputableInPolyTime id (fun b : Bool => [b]) (fun x => (f x).headD false)))

/-- Bounded recursion on notation preserves TM2ComputableInPolyTime. -/
def H3 : Prop :=
  ∀ base step bound : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime id id base) →
    Nonempty (TM2ComputableInPolyTime id id step) →
    Nonempty (TM2ComputableInPolyTime id id bound) →
    Nonempty (TM2ComputableInPolyTime id id (fun x =>
      x.foldr (fun b acc => (step (b :: delimit acc ++ x)).take (bound x).length)
        ((base x).take (bound x).length)))

theorem main : H1 → H2 → H3 → OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨D, G, hG, hdisp⟩
    ⟨h_id, h_nil, h_cons, h_tail, h_del, h_uf, h_us, h_sq, h_comp, h_app, h_br, h_hd⟩ h3
  have hpoly : Nonempty (TM2ComputableInPolyTime id id G) :=
    hG (fun f => Nonempty (TM2ComputableInPolyTime id id f))
      h_id h_nil h_cons h_tail h_del h_uf h_us h_sq h_comp h_app h_br h3
  exact ⟨D, fun x => (G x).headD false, h_hd G hpoly, hdisp⟩

end OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1
