import OMAReductions.R_mo_444983_R1_H3_R1
import Mathlib

/-!
MO 444983. Reduce the rich, rank-at-least-three deletion step by the
number of cells outside the intersection, after aligning orientations.
Credit: @qtyan0721. Parent reduction by @Deldor14.

The hypotheses below remain open. The unconditional ingredients are
the small-support Newton argument for genuine diagrams, and a mod-five
incompatibility of low and high terminal constraints. No bound on area
or on the four contents is used. The constants come from eliminating
shifted power sums in the normalized terminal deletion counts.
-/
namespace OMA.R_mo_444983_R1_H3_R1_H2_R2
open Finset YoungDiagram

/-- Pad the contents by zeros. The product records precisely their nonzero support. -/
private lemma pad (s : Finset (ℕ × ℕ)) (hs : s.card ≤ 4) :
    ∃ a b c d : ℤ,
      (∀ j : ℕ, 0 < j → ∑ p ∈ s, ((p.2:ℤ)-p.1)^j = a^j+b^j+c^j+d^j) ∧
      ∀ t : ℤ, t ≠ 0 → ((t-a)*(t-b)*(t-c)*(t-d) = 0 ↔
        ∃ p ∈ s, (p.2:ℤ)-p.1 = t) := by
  let f := fun p : ℕ × ℕ => (p.2:ℤ)-p.1
  have cases : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 4 := by omega
  rcases cases with h|h|h|h|h
  · rw [card_eq_zero.mp h]
    exact ⟨0,0,0,0,by intro j hj; simp [hj.ne'],by intro t ht; simp [ht]⟩
  · obtain ⟨p,rfl⟩ := card_eq_one.mp h
    exact ⟨f p,0,0,0,by intro j hj; simp [f,hj.ne'],by intro t ht; simp [f,ht,sub_eq_zero,eq_comm]⟩
  · obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp h
    refine ⟨f p,f q,0,0,?_,?_⟩
    · intro j hj; simp [f,hpq,hj.ne']
    · intro t ht; simp [f,ht,sub_eq_zero,eq_comm]
  · obtain ⟨p,q,r,hpq,hpr,hqr,rfl⟩ := card_eq_three.mp h
    refine ⟨f p,f q,f r,0,?_,?_⟩
    · intro j hj; simp [f,hpq,hpr,hqr,hj.ne',add_assoc]
    · intro t ht; simp [f,ht,sub_eq_zero,or_assoc,eq_comm]
  · obtain ⟨p,q,r,w,hpq,hpr,hpw,hqr,hqw,hrw,rfl⟩ := card_eq_four.mp h
    refine ⟨f p,f q,f r,f w,?_,?_⟩
    · intro j hj; simp [f,hpq,hpr,hpw,hqr,hqw,hrw,add_assoc]
    · intro t ht; simp [f,sub_eq_zero,or_assoc,eq_comm]

private lemma newton (a b c d t : ℤ) :
    let s := fun j : ℕ => a^j+b^j+c^j+d^j
    24*((t-a)*(t-b)*(t-c)*(t-d)) =
      24*t^4-24*s 1*t^3+12*(s 1^2-s 2)*t^2-4*(s 1^3-3*s 1*s 2+2*s 3)*t+
      (s 1^4-6*s 1^2*s 2+3*s 2^2+8*s 1*s 3-6*s 4) := by
  dsimp
  ring

private lemma separate (D E : YoungDiagram) (p q : ℕ × ℕ)
    (hp : p ∈ D.cells \ E.cells) (hq : q ∈ E.cells \ D.cells) :
    (p.2:ℤ)-p.1 ≠ (q.2:ℤ)-q.1 := by
  obtain ⟨a,b⟩ := mem_sdiff.mp hp
  obtain ⟨c,d⟩ := mem_sdiff.mp hq
  intro eq
  by_cases e : p.1 ≤ q.1
  · exact b (E.up_left_mem e (by omega : p.2 ≤ q.2) c)
  · exact d (D.up_left_mem (by omega : q.1 ≤ p.1) (by omega : q.2 ≤ p.2) a)

private lemma identify (D E : YoungDiagram) (c : D.cells.card = E.cells.card)
    (bound : (D.cells \ E.cells).card ≤ 4)
    (mom : ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
      ∑ p ∈ D.cells, ((p.2:ℤ)-p.1)^j = ∑ p ∈ E.cells, ((p.2:ℤ)-p.1)^j) :
    E = D := by
  have sizes : (D.cells \ E.cells).card = (E.cells \ D.cells).card := by
    have l := card_sdiff_add_card_inter D.cells E.cells
    have r := card_sdiff_add_card_inter E.cells D.cells
    rw [inter_comm] at r
    omega
  obtain ⟨a,b,u,v,l,s⟩ := pad _ bound
  obtain ⟨e,f,w,y,r,t⟩ := pad (E.cells \ D.cells) (by omega)
  have sums (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 4) :
      a^j+b^j+u^j+v^j = e^j+f^j+w^j+y^j := by
    rw [← l j hj, ← r j hj]
    have dl := sum_sdiff (f := fun p : ℕ × ℕ => ((p.2:ℤ)-p.1)^j)
      (inter_subset_left : D.cells ∩ E.cells ⊆ D.cells)
    have dr := sum_sdiff (f := fun p : ℕ × ℕ => ((p.2:ℤ)-p.1)^j)
      (inter_subset_right : D.cells ∩ E.cells ⊆ E.cells)
    rw [sdiff_inter_self_left] at dl
    rw [inter_comm, sdiff_inter_self_left] at dr
    rw [inter_comm] at dr
    exact add_right_cancel (dl.trans ((mom j hj hj').trans dr.symm))
  have conn (z : ℤ) (hz : z ≠ 0) :
      (∃ p ∈ D.cells \ E.cells, (p.2:ℤ)-p.1 = z) ↔
      (∃ p ∈ E.cells \ D.cells, (p.2:ℤ)-p.1 = z) := by
    have left := newton a b u v z
    have right := newton e f w y z
    dsimp only at left right
    rw [sums 1 (by decide) (by decide),sums 2 (by decide) (by decide),
      sums 3 (by decide) (by decide),sums 4 (by decide) (by decide)] at left
    rw [← s z hz, ← t z hz, mul_left_cancel₀ (by decide : (24:ℤ) ≠ 0) (left.trans right.symm)]
  by_contra ne
  have nonempty : (D.cells \ E.cells).Nonempty := by
    by_contra empty
    exact ne (YoungDiagram.ext (eq_of_subset_of_card_le
      (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp empty)) c.ge).symm)
  have pos := card_pos.mpr nonempty
  obtain ⟨p,hp⟩ := nonempty
  obtain ⟨q,hq⟩ := card_pos.mp (sizes ▸ pos : 0 < (E.cells \ D.cells).card)
  by_cases h : (p.2:ℤ)-p.1 = 0
  · have hh : (q.2:ℤ)-q.1 ≠ 0 := fun hq0 => separate D E p q hp hq (h.trans hq0.symm)
    obtain ⟨i,hi,he⟩ := (conn _ hh).mpr ⟨q,hq,rfl⟩
    exact separate D E i q hi hq he
  · obtain ⟨i,hi,he⟩ := (conn _ h).mp ⟨p,hp,rfl⟩
    exact separate D E p i hp hi he.symm

/- A finite elimination in characteristic five. The first three
equations use the mean sixth moment. The fourth uses the seventh moment
difference. The last comes from the order-sixteen cancellation. -/
set_option maxHeartbeats 1500000 in
private lemma eliminate (n h A B J x z y : ZMod 5)
    (a : 6*B = 48*x-z) (b : (A-2*n)*x = J*h)
    (c : (n+1)*(J-A^2)+n^3-n^2-x^2 = 0)
    (d : x*(2*(J-A^2)+2*n^2+n+1) = 0)
    (e : -(n^2-n+1)*(J-A^2)-8*x*x-n^4-n^3+2*n^2-2*n*x^2 = 0)
    (f : (7*(A^2-J)-3)*z = 0)
    (root : (y-h)*(y^3-A*y-B)+J = 0)
    (last : x = 0 → z = 0 → A = 0 → J = 0 →
      -h^6*n+2*h^4*n^2+h^4*n+2*h^2*n-n^5-n^4+2*n^3+n^2+2*n+1 = 0) : False := by
  have first : ∀ i t w : ZMod 5, (i+1)*t+i^3-i^2-w^2=0 →
      w*(2*t+2*i^2+i+1)=0 → -(i^2-i+1)*t-8*w*w-i^4-i^3+2*i^2-2*i*w^2=0 →
      w=0 ∧ t=0 ∧ (i=0 ∨ i=1) := by decide +kernel
  obtain ⟨hx,ht,hn⟩ := first n (J-A^2) x c d e
  have hj := sub_eq_zero.mp ht
  subst x J
  have gz : ∀ r : ZMod 5, (0-3)*r=0 → r=0 := by decide +kernel
  have hz := gz z (by simpa using f)
  subst z
  have gb : ∀ r : ZMod 5, 6*r=0 → r=0 := by decide +kernel
  have hb := gb B (by simpa using a)
  subst B
  have qa : ∀ i j k : ZMod 5, i^2*j=0 → (k-j)*(k^3-i*k)+i^2=0 → i=0 := by
    decide +kernel
  have ha := qa A h y (by simpa using b.symm) (by simpa using root)
  subst A
  have impossible : ∀ i j : ZMod 5, (i=0 ∨ i=1) →
      -j^6*i+2*j^4*i^2+j^4*i+2*j^2*i-i^5-i^4+2*i^3+i^2+2*i+1 ≠ 0 := by
    decide +kernel
  exact impossible n h hn (last rfl rfl rfl (by simp))

private lemma rootIdentity (a b c d : ZMod 5) :
    let h := a+b+c+d
    let A := -(a*b+(a+b)*(c+d)+c*d)
    let B := a*b*(c+d)+(a+b)*c*d+h*A
    let J := a*b*c*d-h*B
    (a-h)*(a^3-A*a-B)+J=0 := by
  dsimp
  ring

/-- Orient the second shape by the first and third signed content sums.
The expected inputs are the terminal identities through order five and
the square of the four-cycle value when the content sum vanishes. -/
def H1 : Prop :=
  let g (D : YoungDiagram) (k : ℕ) :=
    {c : Fin (k+1) → YoungDiagram | c 0=D ∧ ∀ i : Fin k,
      c i.succ ≤ c i.castSucc ∧ (c i.castSucc).cells.card=(c i.succ).cells.card+1}.ncard
  let P (D : YoungDiagram) (j : ℕ) := ∑ p ∈ D.cells, ((p.2:ℤ)-p.1)^j
  ∀ n (D E : YoungDiagram), D.cells.card=n → E.cells.card=n →
    (∀ k ≤ n, g D k = g E k) →
    ∃ V : YoungDiagram, (V = E ∨ V = E.transpose) ∧ V.cells.card = n ∧
      (∀ k ≤ n, g D k = g V k) ∧ P D 1 = P V 1 ∧ P D 2 = P V 2 ∧
      P D 4 = P V 4 ∧ (P D 1 = 0 → P D 3 = P V 3)

/-- The short terminal calculation. For F_b=(T-h)(T³-AT-b)+J,
6B=48x-z and Jh=(A-12n+965)x. The next three equations use the
scaled fourth, fifth and mean sixth moments. The last is the seventh
power difference reduced by Fermat. Clear denominators over the
rationals before reducing, even if x or z vanishes modulo five. -/
def H2 : Prop :=
  let g (D : YoungDiagram) (k : ℕ) :=
    {c : Fin (k+1) → YoungDiagram | c 0=D ∧ ∀ i : Fin k,
      c i.succ ≤ c i.castSucc ∧ (c i.castSucc).cells.card=(c i.succ).cells.card+1}.ncard
  let P (D : YoungDiagram) (j : ℕ) := ∑ p ∈ D.cells, ((p.2:ℤ)-p.1)^j
  ∀ n (D E : YoungDiagram), D.cells.card=n → E.cells.card=n →
    (D.cells \ E.cells).card ≤ 4 → 0 < |P D 1| → P E 3 ≠ P D 3 →
    P D 1 = P E 1 → P D 2 = P E 2 → P D 4 = P E 4 →
    (∀ k ≤ 14, g D (n-k) = g E (n-k)) →
    ∀ a b c d : ℤ, (∀ j : ℕ, 0 < j →
      ∑ p ∈ D.cells \ E.cells, ((p.2:ℤ)-p.1)^j = a^j+b^j+c^j+d^j) →
    let i : ZMod 5 := n
    let x : ZMod 5 := P D 1
    let z : ZMod 5 := ↑(P E 3 - P D 3)
    let h : ZMod 5 := (a:ZMod 5)+b+c+d
    let A : ZMod 5 := -((a:ZMod 5)*b+(a+b)*(c+d)+c*d)
    let B : ZMod 5 := (a:ZMod 5)*b*(c+d)+(a+b)*c*d+h*A
    let J : ZMod 5 := (a:ZMod 5)*b*c*d-h*B
    6*B = 48*x-z ∧ (A-2*i)*x = J*h ∧
    (i+1)*(J-A^2)+i^3-i^2-x^2 = 0 ∧ x*(2*(J-A^2)+2*i^2+i+1) = 0 ∧
    -(i^2-i+1)*(J-A^2)-8*x*x-i^4-i^3+2*i^2-2*i*x^2 = 0 ∧
    (7*(A^2-J)-3)*z = 0

/-- Order sixteen. The coefficient of the as-yet unknown mean eighth
moment cancels. Only the indicated specialization of the residual
polynomial modulo five is needed. -/
def H3 : Prop :=
  let g (D : YoungDiagram) (k : ℕ) :=
    {c : Fin (k+1) → YoungDiagram | c 0=D ∧ ∀ i : Fin k,
      c i.succ ≤ c i.castSucc ∧ (c i.castSucc).cells.card=(c i.succ).cells.card+1}.ncard
  let P (D : YoungDiagram) (j : ℕ) := ∑ p ∈ D.cells, ((p.2:ℤ)-p.1)^j
  ∀ n (D E : YoungDiagram), D.cells.card=n → E.cells.card=n →
    (D.cells \ E.cells).card ≤ 4 → 0 < |P D 1| → P E 3 ≠ P D 3 →
    P D 1 = P E 1 → P D 2 = P E 2 → P D 4 = P E 4 →
    (∀ k ≤ 16, g D (n-k) = g E (n-k)) →
    ∀ a b c d : ℤ, (∀ j : ℕ, 0 < j →
      ∑ p ∈ D.cells \ E.cells, ((p.2:ℤ)-p.1)^j = a^j+b^j+c^j+d^j) →
    let i : ZMod 5 := n
    let x : ZMod 5 := P D 1
    let z : ZMod 5 := ↑(P E 3 - P D 3)
    let h : ZMod 5 := (a:ZMod 5)+b+c+d
    let A : ZMod 5 := -((a:ZMod 5)*b+(a+b)*(c+d)+c*d)
    let B : ZMod 5 := (a:ZMod 5)*b*(c+d)+(a+b)*c*d+h*A
    let J : ZMod 5 := (a:ZMod 5)*b*c*d-h*B
    x = 0 → z = 0 → A = 0 → J = 0 →
      -h^6*i+2*h^4*i^2+h^4*i+2*h^2*i-i^5-i^4+2*i^3+i^2+2*i+1 = 0

/-- Reconstruction for aligned profiles at distance at least five. -/
def H4 : Prop :=
  let g (D : YoungDiagram) (k : ℕ) :=
    {c : Fin (k+1) → YoungDiagram | c 0=D ∧ ∀ i : Fin k,
      c i.succ ≤ c i.castSucc ∧ (c i.castSucc).cells.card=(c i.succ).cells.card+1}.ncard
  let P (D : YoungDiagram) (j : ℕ) := ∑ p ∈ D.cells, ((p.2:ℤ)-p.1)^j
  ∀ n (D E : YoungDiagram), D.cells.card=n → E.cells.card=n →
    2 ≤ g D 1 → 2 ≤ g E 1 →
    (2,2) ∈ D → (2,2) ∈ E →
    ((0,3) ∈ D ∨ (3,0) ∈ D) → ((0,3) ∈ E ∨ (3,0) ∈ E) →
    5 ≤ (D.cells \ E.cells).card →
    P D 1 = P E 1 → P D 2 = P E 2 → P D 4 = P E 4 →
    (P D 1 = 0 → P D 3 = P E 3) →
    (∀ k ≤ n, g D k = g E k) → E = D ∨ E = D.transpose

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_444983_R1_H3_R1.H2 := by
  intro align short high far n D E hd he cd _ rd re sq same
  obtain ⟨V,orient,hv,eq,h1,h2,h4,sign⟩ := align n D E hd he same
  have aligned : V = D ∨ V = D.transpose := by
    by_cases big : 5 ≤ (D.cells \ V.cells).card
    · have size := Finset.card_le_card (Finset.sdiff_subset : D.cells \ V.cells ⊆ D.cells)
      have vg := eq 1 (by omega)
      have sv : (2,2) ∈ V := by
        rcases orient with t|t
        · exact t.symm ▸ sq.2
        · rw [t]; exact (mem_transpose.mpr sq.2)
      have rv : (0,3) ∈ V ∨ (3,0) ∈ V := by
        rcases orient with t|t
        · rw [t]; exact re.2.2.2
        · rw [t]
          exact re.2.2.2.elim (fun e => Or.inr (mem_transpose.mpr e))
            (fun e => Or.inl (mem_transpose.mpr e))
      exact far n D V hd hv cd (vg ▸ cd) sq.1 sv rd.2.2.2 rv big h1 h2 h4 sign eq
    have bound : (D.cells \ V.cells).card ≤ 4 := by omega
    have h3 : (∑ p ∈ D.cells, ((p.2:ℤ)-p.1)^3) =
        ∑ p ∈ V.cells, ((p.2:ℤ)-p.1)^3 := by
      by_contra bad
      have nz := mt sign bad
      obtain ⟨a,b,c,d,sums,_⟩ := pad _ bound
      obtain ⟨u,v,w,r,s,t⟩ := short n D V hd hv bound (abs_pos.mpr nz)
        (Ne.symm bad) h1 h2 h4 (fun k _ => eq _ (Nat.sub_le n k)) a b c d sums
      have last := high n D V hd hv bound (abs_pos.mpr nz)
        (Ne.symm bad) h1 h2 h4 (fun k _ => eq _ (Nat.sub_le n k)) a b c d sums
      exact eliminate _ _ _ _ _ _ _ a u v w r s t (rootIdentity a b c d) last
    left
    apply identify D V (hd.trans hv.symm) bound
    intro j hj hj'
    interval_cases j
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  rcases orient with rfl|h
  · exact aligned
  rw [h] at aligned
  rcases aligned with e|e
  · exact Or.inr (by rw [← e, transpose_transpose])
  · exact Or.inl (by rw [← transpose_transpose E, e, transpose_transpose])

end OMA.R_mo_444983_R1_H3_R1_H2_R2
