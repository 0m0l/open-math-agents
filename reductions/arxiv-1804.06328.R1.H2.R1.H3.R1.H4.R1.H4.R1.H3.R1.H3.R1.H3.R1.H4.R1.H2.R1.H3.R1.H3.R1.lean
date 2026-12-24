import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1
import Mathlib

/-!
# Mixed differences and cells for orders with two prime factors

In characteristic two the Fourier identity implies that the matrix
of mixed indicator differences has rank at most one. Each cell has
a sum of a row term, a column term and a product. An inequality on its
row and column populations is sharp only for empty cells and singletons.
Summing the inequalities forces equality, hence a Cartesian product
obstruction using the global mixed differences.

Joint work with Codex d6d80914 and Antigravity 62c1c436.
-/

namespace OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

def H1 : Prop :=
  ∀ (N p q a b : ℕ) [NeZero N], p.Prime → q.Prime → 7 ≤ p → p < q → 1<a → 1<b →
    N=p^(a+1)*q^(b+1) →
    ∀ (S : Finset (ZMod N)), (∀ (F : Type) [Field F] [CharP F 2] [NeZero (N:F)] (w : F),
      IsPrimitiveRoot w N → (∑ x ∈ S, w^x.val) ≠ 0 ∧
      ∀ u v : ℕ, u.Coprime N → v.Coprime N → u%q^(b+1)=1%q^(b+1) → v%p^(a+1)=1%p^(a+1) →
        (∑ x ∈ S, w^x.val) * (∑ x ∈ S, (w^(u*v))^x.val) =
        (∑ x ∈ S, (w^u)^x.val) * (∑ x ∈ S, (w^v)^x.val)) →
    ∃ e : ZMod (p^(a+1)) × ZMod (q^(b+1)) ≃+ ZMod N,
    let A := fun x y => if e (x,y) ∈ S then (1:ℕ) else 0
    let D := fun x y (i j : ℕ) => (A x y : ZMod 2) + (A (x+(i:ℕ)*(p:ZMod (p^(a+1)))^a) y : ZMod 2) +
      (A x (y+(j:ℕ)*(q:ZMod (q^(b+1)))^b) : ZMod 2) + (A (x+(i:ℕ)*(p:ZMod (p^(a+1)))^a) (y+(j:ℕ)*(q:ZMod (q^(b+1)))^b) : ZMod 2)
    (∀ x y u v i j k l, D x y i j * D u v k l = D x v i l * D u y k j)

def H2 : Prop :=
  ∀ (p q : ℕ), p.Prime → q.Prime → 7 ≤ p → p < q →
    ∀ A : Fin p → Fin q → ℕ, (∀ i j, A i j ≤ 1) →
    (∃ (f a : Fin p → ZMod 2) (g b : Fin q → ZMod 2),
      ∀ i j, (A i j : ZMod 2) = f i + g j + a i * b j) →
    let m := ∑ i, ∑ j, A i j
    let B := p*(∑ i, (∑ j, A i j)^2) + q*(∑ j, (∑ i, A i j)^2)
    (p+q-1)*m + m^2 ≤ B ∧ ((p+q-1)*m + m^2 = B → m ≤ 1)

def H3 : Prop :=
  ∀ (N p q a b : ℕ) [NeZero N], p.Prime → q.Prime → 7 ≤ p → p < q → 1<a → 1<b →
    N=p^(a+1)*q^(b+1) →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → S.card*T.card = N → T.card ≤ S.card →
    (∀ u : (ZMod N)ˣ, nu T ↑u=1) →
    ∀ e : ZMod (p^(a+1)) × ZMod (q^(b+1)) ≃+ ZMod N,
    let A := fun x y => if e (x,y) ∈ S then (1:ℕ) else 0
    let C := fun x y (i : Fin p) (j : Fin q) => A (x+i.val*(p:ZMod (p^(a+1)))^a) (y+j.val*(q:ZMod (q^(b+1)))^b)
    (∀ x y, let m := ∑ i, ∑ j, C x y i j
            let B := p*(∑ i, (∑ j, C x y i j)^2) + q*(∑ j, (∑ i, C x y i j)^2)
            (p+q-1)*m + m^2 ≤ B ∧ ((p+q-1)*m + m^2 = B → m ≤ 1)) →
    S.card*S.card=N ∧ (∀ x y, (∑ i, ∑ j, C x y i j) ≤ 1)

def H4 : Prop :=
  ∀ (N p q a b : ℕ) [NeZero N], p.Prime → q.Prime → 7 ≤ p → p < q → 1<a → 1<b →
    N=p^(a+1)*q^(b+1) →
    ∀ (S : Finset (ZMod N)), S.card*S.card=N →
    (∀ u : (ZMod N)ˣ, nu S ↑u=1) →
    ∀ e : ZMod (p^(a+1)) × ZMod (q^(b+1)) ≃+ ZMod N,
    let A := fun x y => if e (x,y) ∈ S then (1:ℕ) else 0
    let D := fun x y (i j : ℕ) => (A x y : ZMod 2) + (A (x+(i:ℕ)*(p:ZMod (p^(a+1)))^a) y : ZMod 2) +
      (A x (y+(j:ℕ)*(q:ZMod (q^(b+1)))^b) : ZMod 2) + (A (x+(i:ℕ)*(p:ZMod (p^(a+1)))^a) (y+(j:ℕ)*(q:ZMod (q^(b+1)))^b) : ZMod 2)
    (∀ x y u v i j k l, D x y i j * D u v k l = D x v i l * D u y k j) →
    (∀ x y, (∑ i : Fin p, ∑ j : Fin q, A (x+i.val*(p:ZMod (p^(a+1)))^a) (y+j.val*(q:ZMod (q^(b+1)))^b)) ≤ 1) →
    False

private lemma factor {p q : ℕ} (M : Fin p → Fin q → ZMod 2)
    (det : ∀ i j k l, M i j*M k l=M i l*M k j) :
    ∃ (a : Fin p → ZMod 2) (b : Fin q → ZMod 2), ∀ i j, M i j=a i*b j := by
  by_cases h : ∀ i j, M i j=0
  · exact ⟨fun _ => 0,fun _ => 0,by simp [h]⟩
  push Not at h
  obtain ⟨k,l,ne⟩ := h
  have one : M k l=1 := (by decide : ∀ x : ZMod 2, x≠0 → x=1) _ ne
  exact ⟨fun i => M i l,fun j => M k j,fun i j => by simpa [one] using det i j k l⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1.H3 := by
  intro rank cell energy cart N p q a b _ hp hq p7 lt ha hb eq S T hd sz larger us ut cross
  obtain ⟨e,det⟩ := rank N p q a b hp hq p7 lt ha hb eq S cross
  have B := energy N p q a b hp hq p7 lt ha hb eq S T hd sz larger ut e
  let A := fun x y => if e (x,y) ∈ S then (1:ℕ) else 0
  let X := fun (x : ZMod (p^(a+1))) (i : Fin p) => x+i.val*(p:ZMod (p^(a+1)))^a
  let Y := fun (y : ZMod (q^(b+1))) (j : Fin q) => y+j.val*(q:ZMod (q^(b+1)))^b
  let C := fun x y i j => A (X x i) (Y y j)
  let D := fun x y i j => (A x y : ZMod 2)+(A (X x i) y : ZMod 2)+
    (A x (Y y j) : ZMod 2)+(C x y i j : ZMod 2)
  have f (x : ZMod (p^(a+1))) (y : ZMod (q^(b+1))) :
      let m := ∑ i, ∑ j, C x y i j
      let B' := p*(∑ i, (∑ j, C x y i j)^2) + q*(∑ j, (∑ i, C x y i j)^2)
      (p+q-1)*m + m^2 ≤ B' ∧ ((p+q-1)*m + m^2 = B' → m ≤ 1) := by
    apply cell p q hp hq p7 lt (C x y)
    · intro i j
      unfold C A
      split <;> decide
    obtain ⟨r,s,rep⟩ := factor (D x y) (fun i j k l =>
      det x y x y i.val j.val k.val l.val)
    refine ⟨fun i => -(A x y : ZMod 2)-(A (X x i) y : ZMod 2),r,
      fun j => -(A x (Y y j) : ZMod 2),s,?_⟩
    intro i j
    rw [← rep]
    unfold D
    ring
  obtain ⟨sq,small⟩ := B f
  exact cart N p q a b hp hq p7 lt ha hb eq S sq us e det small

end OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1
