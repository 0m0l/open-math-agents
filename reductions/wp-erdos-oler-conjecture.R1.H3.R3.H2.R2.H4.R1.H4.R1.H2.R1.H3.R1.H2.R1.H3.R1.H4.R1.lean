import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1
import Mathlib

/-!
# Excess at most five on a surface that is the lattice off a finite set

The surface is a plane: finitely supported flows are boundaries, directions with prescribed turns close up, and a
development covers the lattice with a deficit of six edges (`H1`). A triangulated surface with these properties and the
budget has excess at most five (`H2`).

Mathematical source: drdedge/erdos-oler-lean, following Wang, Yue and Zeng, arXiv:2612.21789v1 (withdrawn). The plane
geometry also uses open-math-agents PR #269695. Prepared with AI assistance (Claude Code).
-/

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1
open Finset

/-- A surface that is the lattice off a finite set, of total curvature zero, is a plane. -/
def H1 : Prop :=
 ∀(V B:Type)(t:B→V)(r f:Equiv.Perm B)(C:Finset V)(E:Finset B)(Q:Finset _)(a:B→(ℤ×ℤ)×ZMod 6),let g v:={d|t d=v}.ncard;let A x y:=∃d,t d=x∧t (r d)=y;let z:ZMod 6→ℤ×ℤ:=![(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)];(∀v,4≤g v∧(v∉C→ g v=6))∧∑v∈C,(g v-6:ℤ)=0∧(∀d,r (r d)=d∧f (f (f d))=d∧t (f d)=t (r d)∧t d≠t (r d))∧(∀d b,t d=t b→(t (r d)=t (r b)→d=b)∧∃n:ℕ,(r∘f.symm)^[n] d=b)∧(∀x y z,A x y→A y z→A z x→∃d,t d=x∧(t (f d)=y∧t (f (f d))=z∨t (f d)=z∧t (f (f d))=y))∧(∀x y,Relation.ReflTransGen A x y)∧#E+6=#Q∧(∀d∉E,let R:=((a d).1+z (a d).2,(a d).2+3);a d∉Q∧f d∉E∧a (f d)=(R.1,(a d).2+2)∧(r d∈E→R∈Q)∧(r d∉E→a (r d)=R)∧∀b∉E,(a d=a b→d=b)∧((a d).1=(a b).1↔t d=t b))∧(∀p∉Q,∃d∉E,a d=p)→
 (∀ c : B → ℤ, (Function.support c).Finite → (∀ d, c (r d) = -c d) → (∀ v, ∑ᶠ d ∈ {d | t d = v}, c d = 0) →
  ∃ p : B → ℤ, (Function.support p).Finite ∧ ∀ d, p (f d) = p d ∧ p (r d) = p d + c d) ∧
 (∀ (S : Finset B) (b : B → ZMod 6), (∀ d ∈ S, r d ∉ S) → (∀ d, b (r d) = -b d) →
  (∀ d, d ∉ S → r d ∉ S → b d = 0) → (∀ v, (g v : ZMod 6) = ∑ᶠ d ∈ {d | t d = v}, b d) →
  ∃ k : B → ZMod 6, (∀ d, k (f d) = k d + 2 ∧ k (r d) = k d + 3 + b d) ∧
   ∑ d ∈ S, (z (k d) - z (k d + b d)) = 0) ∧
 (∀ (S : Finset B) (p : B → (ℤ × ℤ) × ZMod 6), (∀ d, p (f d) = ((p d).1 + z (p d).2, (p d).2 + 2)) →
  (∀ d, d ∉ S → p (r d) = ((p d).1 + z (p d).2, (p d).2 + 3)) → (∀ d ∈ S, r d ∈ S) →
  (∀ l, {d | p d = l}.Finite) ∧ ∃ F : Finset ((ℤ × ℤ) × ZMod 6), (∀ l, l ∉ F → {d | p d = l}.ncard = 1) ∧
   ∀ G, F ⊆ G → ∑ l ∈ G, {d | p d = l}.ncard + 6 = #G)

/-- A plane triangulated surface with the budget has excess at most five. -/
def H2 : Prop :=
 ¬ ∃ (V D : Type) (t : D → V) (r f : Equiv.Perm D) (C : Finset V),
 let g := fun v => {d | t d = v}.ncard
 let A := fun x y => ∃ d, t d = x ∧ t (r d) = y
 let m := fun d => t (f (f d))
 let z := fun i : ZMod 6 => (![(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)] : Fin 6 → ℤ × ℤ) i
 5 < ∑ v ∈ C, (g v - 6) ∧
 (∀ d, r (r d) = d ∧ r d ≠ d ∧ f (f (f d)) = d ∧ f d ≠ d ∧ t (f d) = t (r d) ∧ t d ≠ t (r d)) ∧
 (∀ v, {d | t d = v}.Finite ∧ 4 ≤ g v ∧ (v ∉ C → g v = 6)) ∧ ∑ v ∈ C, ((g v : ℤ) - 6) = 0 ∧
 (∀ d e, t d = t e → (t (r d) = t (r e) → d = e) ∧ ∃ n : ℕ, (r ∘ f.symm)^[n] d = e) ∧
 (∀ x y w, A x y → A y w → A w x → ∃ d, t d = x ∧ (t (f d) = y ∧ m d = w ∨ t (f d) = w ∧ m d = y)) ∧
 (∀ x y, Relation.ReflTransGen A x y) ∧
 (∀ c : D → ℤ, (Function.support c).Finite → (∀ d, c (r d) = -c d) → (∀ v, ∑ᶠ d ∈ {d | t d = v}, c d = 0) →
  ∃ p : D → ℤ, (Function.support p).Finite ∧ ∀ d, p (f d) = p d ∧ p (r d) = p d + c d) ∧
 (∀ (S : Finset D) (b : D → ZMod 6), (∀ d ∈ S, r d ∉ S) → (∀ d, b (r d) = -b d) →
  (∀ d, d ∉ S → r d ∉ S → b d = 0) → (∀ v, (g v : ZMod 6) = ∑ᶠ d ∈ {d | t d = v}, b d) →
  ∃ k : D → ZMod 6, (∀ d, k (f d) = k d + 2 ∧ k (r d) = k d + 3 + b d) ∧
   ∑ d ∈ S, (z (k d) - z (k d + b d)) = 0) ∧
 (∀ (S : Finset D) (p : D → (ℤ × ℤ) × ZMod 6), (∀ d, p (f d) = ((p d).1 + z (p d).2, (p d).2 + 2)) →
  (∀ d, d ∉ S → p (r d) = ((p d).1 + z (p d).2, (p d).2 + 3)) → (∀ d ∈ S, r d ∈ S) →
  (∀ l, {d | p d = l}.Finite) ∧ ∃ F : Finset ((ℤ × ℤ) × ZMod 6), (∀ l, l ∉ F → {d | p d = l}.ncard = 1) ∧
   ∀ G, F ⊆ G → ∑ l ∈ G, {d | p d = l}.ncard + 6 = #G) ∧
 (∀ (a : V → ℝ) (F : Finset D), (∀ d ∈ F, r d ∈ F) → (∀ d, a (t d) + a (t (r d)) - 2 * a (m d) ≤ 2) →
  (∀ d, d ∉ F → a (t d) + a (t (r d)) - a (m d) - a (m (r d)) ≤ 1) →
  (∀ d, a (t d) - a (t (r d)) ≤ 12 / 5 ∧ 2 * a (t d) - a (t (r d)) - a (t (r ((r ∘ f.symm)^[3] d))) ≤ 12 / 5) →
  60 * ∑ v ∈ C, a v * ((g v : ℝ) - 6) < 200 + 15 * (#F : ℝ))

theorem main : H1 → H2 → OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1.H4 := by
  rintro plane none ⟨V,D,t,r,f,C,E,Q,a,ex,deg,sum0,h1,h2,h3,h4,h5,h6,h7,bud⟩
  obtain ⟨e1,e2,e3⟩ := plane V D t r f C E Q a ⟨deg,sum0,h1,h2,h3,h4,h5,h6,h7⟩
  have ne : ∀ d, f d ≠ d := fun d h => (h1 d).2.2.2 (by rw [← (h1 d).2.2.1, h])
  have ne' : ∀ d, r d ≠ d := fun d h => (h1 d).2.2.2 (by rw [h])
  refine none ⟨V,D,t,r,f,C,ex,fun d => ⟨(h1 d).1,ne' d,(h1 d).2.1,ne d,(h1 d).2.2⟩,fun v => ⟨?_,deg v⟩,sum0,
    h2,h3,h4,e1,e2,e3,bud⟩
  exact Set.finite_of_ncard_ne_zero (by have h : 4 ≤ {d | t d = v}.ncard := (deg v).1; omega)

end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1
