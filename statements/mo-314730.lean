import Mathlib.Init
/-!
Take h the hyperelliptic involution, g the first chain twist, and hg.
This works on EVERY curve individually, so needs no symmetry assumption
on the nine pictured curves. It gives only the literal mod-2 cancellation,
not a spine construction. The three mapping classes are distinct even
though h is in the kernel of the curve action.

Use the standard genus-two chain presentation (Birman–Hilden).
A is the ascending product of five chain twists and B the descending
product. We use the presentation relation [AB,t₁]=1, together with
the usual braid slides tᵢ₊₁ A=A tᵢ and tᵢ B=B tᵢ₊₁. The chain twists
generate. Curves are encoded by their Dehn twists (injective on essential
unoriented isotopy classes); their action is conjugation. To distinguish
the elements use the integral homology action in the basis of the first
four chain classes, with fifth class −c₁−c₃. We use the actual twist
transvections, not just their reduction modulo two.
-/
namespace OMA.S_mo_314730
abbrev V := Int × Int × Int × Int
def trans (i : Fin 5) (p : V) : V :=
  let (a,b,c,d) := p
  match i.val with
  | 0 => (a+b,b,c,d)
  | 1 => (a,b+c-a,c,d)
  | 2 => (a,b,c+d-b,d)
  | 3 => (a,b,c,d-c)
  | _ => (a+d,b,c+d,d)

variable {G : Type} [Mul G]
def up (t : Fin 5 → G) := t 0 * (t 1 * (t 2 * (t 3 * t 4)))
def down (t : Fin 5 → G) := t 4 * (t 3 * (t 2 * (t 1 * t 0)))
def hyp (t : Fin 5 → G) := up t * down t

theorem main :
  ∀ {G : Type} [Mul G] (e : G) (t : Fin 5 → G)
    (ρ : G → V → V),
    (∀ a b c : G, (a*b)*c = a*(b*c)) →
    (∀ h, (∀ i, h*t i=t i*h) → ∀ y, h*y=y*h) →
    (hyp t * t 0 = t 0 * hyp t) →
    (∀ i : Fin 4, t i.succ * up t = up t * t i.castSucc) →
    (∀ i : Fin 4, t i.castSucc * down t = down t * t i.succ) →
    (∀ v, ρ e v = v) → (∀ a b v, ρ (a*b) v = ρ a (ρ b v)) →
    (∀ i v, ρ (t i) v = trans i v) →
    let h := hyp t
    let g := t 0
    h ≠ e ∧ g ≠ e ∧ h*g ≠ e ∧ h ≠ g ∧ h ≠ h*g ∧ g ≠ h*g ∧
    ∀ (C : Type) (tw : C → G) (act : G → C → C),
      (∀ a b, tw a = tw b → a=b) →
      (∀ a b c : G, a*c=b*c → a=b) →
      (∀ a x, tw (act a x)*a = a*tw x) →
      (∀ a b x, act (a*b) x = act a (act b x)) →
      ∀ x, act h x=x ∧ act (h*g) x=act g x ∧
        ∀ P : C → Bool, xor (xor (P x) (P (act h x)))
          (xor (P (act g x)) (P (act (h*g) x))) = false := by
  sorry
end OMA.S_mo_314730
