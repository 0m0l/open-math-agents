import OMAReductions.R_opg_monochromatic_reachability_vs_rainbow_triangles_R1_H2_R1_H2_R1

-- Reduction opg-monochromatic-reachability-vs-rainbow-triangles.R1.H2.R1.H2.R1.H2.R2 of step opg-monochromatic-reachability-vs-rainbow-triangles.R1.H2.R1.H2.R1.H2
-- Credit: @Cameron-Lyons

/- A transitive-relation reduction of the Sands–Sauer–Woodrow problem.

The theorem used below actually works without either extra premise of the
special-cycle step. The aim is to give three purely relational obstruction
problems. None of them quantifies over paths. The permutation s describes
the unique misses in a least obstruction. The last two common conditions
exclude certain symmetries and force every colour across every indicated
cut, even after changing the orientation and colouring of the tournament.

New ingredients here are the rigidity under all supported rainbow-free
choices of arcs, layerExclusion and orbitReturn. In any finite tournament
without a rainbow directed triangle, two distinct vertices related by an
automorphism that permutes the three colours have monochromatic paths
in both directions. The proof uses the odd order of a tournament symmetry.
If a return were missing, the colours would rotate in a cycle of length
three. Every third vertex is then connected in one colour and the three
layers use distinct colours. This forces the colours of all cross arcs by
direction. Two successive steps of the same sign force their shortcut by
the triangle condition. Iteration gives the forbidden return.

References include Shen Minggang's missed-cycle observation and
Georgakopoulos and Sprüssel, On 3-coloured tournaments, arXiv:0904.1967,
Lemma 2.1, Proposition 2.8 and Problem 2.1. The two-periodic proof is
adapted from Proposition 2.8. See also my root notes 2952999 and 2953000.
The three remaining obstruction questions are open. -/

namespace OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R1_H2_R1_H2_R1_H2_R2

open OMA.S_opg_monochromatic_reachability_vs_rainbow_triangles
open Equiv Relation


lemma exhaustive {b : ℕ → Fin 3} (h : ((∀ i j : ℕ, i%3 = j%3 → b i = b j) ∧
      (∀ i j : ℕ, i%3 ≠ j%3 → b i ≠ b j))) (i : ℕ) (k : Fin 3) :
    k = b i ∨ k = b (i+1) ∨ k = b (i+2) := by
  have h1 := h.2 i (i+1) (by omega)
  have h2 := h.2 i (i+2) (by omega)
  have h3 := h.2 (i+1) (i+2) (by omega)
  have t : ∀ a b c d : Fin 3, a ≠ b → a ≠ c → b ≠ c → d = a ∨ d = b ∨ d = c := by decide
  exact t _ _ _ k h1 h2 h3

/- Three layers with simultaneous strong connections in distinct colours
cannot carry a cyclic word of protected arcs of period three. -/
set_option maxHeartbeats 1800000 in
lemma layerExclusion (A : ℕ → ℕ → Prop) (C : ℕ → ℕ → Fin 3)
    (R : Fin 3 → ℕ → ℕ → Prop) (e q : ℕ → Fin 3)
    (edges : ∀ i, A i (i+1))
    (col : ∀ i, C i (i+1) = e i)
    (cover : ∀ a j, j % 3 = a % 3 → A (a+2) j ∨ A j (a+2))
    (step : ∀ i j, A i j → R (C i j) i j)
    (trans : ∀ {k i j l}, R k i j → R k j l → R k i l)
    (miss : ∀ i k, ¬ R k (i+1) i)
    (layer : ∀ k i j, i % 3 = j % 3 → k = q i → R k i j)
    (ephase : ((∀ i j : ℕ, i%3 = j%3 → e i = e j) ∧
      (∀ i j : ℕ, i%3 ≠ j%3 → e i ≠ e j)))
    (qphase : ((∀ i j : ℕ, i%3 = j%3 → q i = q j) ∧
      (∀ i j : ℕ, i%3 ≠ j%3 → q i ≠ q j)))
    (nr : ∀ i j l, A i j → A j l → A l i → C i j ≠ C j l → C j l ≠ C l i → C i j ≠ C l i → False)
    (n : ℕ) (hn : 0 < n) (hp : ∀ i k, R k (i+3*n) i) : False := by
  have along (i : ℕ) : R (e i) i (i+1) := by
    rw [← col i]
    exact step _ _ (edges i)

  have reverse (a j : ℕ) (hj0 : 0 < j) (hj : j % 3 = a % 3) (h : A j (a+2)) :
      C j (a+2) = q (a+1) := by
    have p := step _ _ h
    rcases exhaustive qphase a (C j (a+2)) with k|k|k
    · have t := layer (C j (a+2)) (a+2+1) j (by omega)
        (k.trans (qphase.1 _ _ (by omega)))
      exact False.elim (miss (a+2) _ (trans t p))
    · exact k
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      exact False.elim (miss i _ (trans p (layer _ _ i (by omega) k)))

  have forward (a j : ℕ) (hj : j % 3 = a % 3) (h : A (a+2) j) :
      C (a+2) j = e (a+2) := by
    have p := step _ _ h
    let k := C (a+2) j
    have s := along (a+1)
    have u := along j
    have w := along (j+1)
    rcases exhaustive ephase a k with h0|h1|h2
    · rw [← ephase.1 a j hj.symm, ← h0] at u
      have z := along a
      rw [← h0] at z
      rcases exhaustive qphase a k with b|b|b
      · have t := layer k j a (by omega) (b.trans (qphase.1 _ _ hj.symm))
        exact False.elim (miss (a+1) _ (trans p (trans t z)))
      · have t := layer k (j+1) (a+1) (by omega)
          (b.trans (qphase.1 _ _ (by omega)))
        exact False.elim (miss (a+1) _ (trans p (trans u t)))
      · have t := layer k (j+1+1) (a+2) (by omega)
          (b.trans (qphase.1 _ _ (by omega)))
        exact False.elim (miss (j+1) _ (trans t (trans p u)))
    · rw [← h1] at s
      rw [← ephase.1 (a+1) (j+1) (by omega), ← h1] at w
      rcases exhaustive qphase a k with b|b|b
      · have t := layer k j a (by omega) (b.trans (qphase.1 _ _ hj.symm))
        exact False.elim (miss a _ (trans (trans s p) t))
      · have t := layer k (j+1) (a+1) (by omega)
          (b.trans (qphase.1 _ _ (by omega)))
        exact False.elim (miss j _ (trans t (trans s p)))
      · have t := layer k (j+1+1) (a+2) (by omega)
          (b.trans (qphase.1 _ _ (by omega)))
        exact False.elim (miss j _ (trans w (trans t p)))
    · exact h2

  have single (i j : ℕ) (hi : 2 ≤ i) (hj : j % 3 = (i+1) % 3) (h : A i j) :
      C i j = e i := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.add_comm 2 a] at h hj ⊢
    exact forward a j (by omega) h

  have double (i j : ℕ) (hi : 0 < i) (hj : 2 ≤ j) (hij : j % 3 = (i+2) % 3)
      (h : A i j) : C i j = q (i+1) := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [Nat.add_comm 2 a] at h hij ⊢
    exact (reverse a i hi (by omega) h).trans (qphase.1 _ _ (by omega))

  have twice₁ (i j l : ℕ) (hi : 2 ≤ i) (hj : 2 ≤ j) (hl : 2 ≤ l)
      (hij : j % 3 = (i+1) % 3) (hjl : l % 3 = (j+1) % 3)
      (h : A i j) (g : A j l) : A i l := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [Nat.add_comm 2 a] at g hjl ⊢
    rcases cover a i (by omega) with r|r
    · exfalso
      apply nr _ _ _ h g r
      all_goals
        simp only [single _ _ hi hij h, single _ _ hj hjl g,
          single _ _ (by omega) (by omega) r]
        exact ephase.2 _ _ (by omega)
    · exact r

  have twice₂ (i j l : ℕ) (hi : 2 ≤ i) (hj : 2 ≤ j) (hl : 2 ≤ l)
      (hij : j % 3 = (i+2) % 3) (hjl : l % 3 = (j+2) % 3)
      (h : A i j) (g : A j l) : A i l := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.add_comm 2 a] at h hij ⊢
    rcases cover a l (by omega) with r|r
    · exact r
    · exfalso
      have e1 := double _ _ (by omega) hj hij h
      have e2 := double _ _ (by omega) hl hjl g
      have e3 := double _ _ (by omega) (by omega) (by omega) r
      apply nr _ _ _ h g r
      all_goals
        simp only [e1,e2,e3]
        exact qphase.2 _ _ (by omega)

  have long (i : ℕ) (hi : 2 ≤ i) (t : ℕ) : A i (i+3*t+1) := by
    induction t with
    | zero => simpa using edges i
    | succ t ih =>
      have s := twice₁ i (i+3*t+1) (i+3*t+2) hi (by omega) (by omega)
        (by omega) (by omega) ih (edges _)
      have u := twice₁ (i+3*t+2) (i+3*t+3) (i+3*t+4) (by omega) (by omega)
        (by omega) (by omega) (by omega) (edges _) (edges _)
      rw [show i+3*(t+1)+1 = i+3*t+4 by omega]
      exact twice₂ _ _ _ hi (by omega) (by omega) (by omega) (by omega) s u

  have h := twice₁ 3 (3+3*(n-1)+1) (3+3*(n-1)+2) (by omega) (by omega)
    (by omega) (by omega) (by omega) (long 3 (by omega) (n-1)) (edges _)
  rw [show 3+3*(n-1)+2 = 2+3*n by omega] at h
  exact miss 2 _ (trans (step _ _ h) (hp 2 _))

variable {V : Type}
  {G : Digraph V} {C : V → V → Fin 3} {f : Perm V} {p : Perm (Fin 3)}

section Permutation
variable (S : ((∀ x y, G.Adj x y ↔ G.Adj (f x) (f y)) ∧
      (∀ x y, G.Adj x y → C (f x) (f y) = p (C x y))))
include S
lemma inverseAction : ((∀ x y, G.Adj x y ↔ G.Adj (f.symm x) (f.symm y)) ∧
      (∀ x y, G.Adj x y → C (f.symm x) (f.symm y) = p.symm (C x y))) := by
  constructor
  · intro x y
    simpa using (S.1 (f.symm x) (f.symm y)).symm
  · intro x y h
    have a := (S.1 (f.symm x) (f.symm y)).mpr (by simpa)
    apply p.injective
    simpa using (S.2 _ _ a).symm

lemma powerAction (n : ℕ) : ((∀ x y, G.Adj x y ↔ G.Adj ((f ^ n) x) ((f ^ n) y)) ∧
      (∀ x y, G.Adj x y → C ((f ^ n) x) ((f ^ n) y) = (p ^ n) (C x y))) := by
  induction n with
  | zero => exact ⟨by simp, by simp⟩
  | succ n ih =>
    rw [pow_succ',pow_succ']
    exact ⟨fun x y => (ih.1 _ _).trans (S.1 _ _), fun x y h =>
      (S.2 _ _ ((ih.1 _ _).mp h)).trans (congrArg p (ih.2 _ _ h))⟩

lemma push {x y : V} {k : Fin 3} (a : ReflTransGen (fun x y => G.Adj x y ∧ C x y = k) x y) : ReflTransGen (fun x y => G.Adj x y ∧ C x y = (p k)) (f x) (f y) := by
  induction a with
  | refl => exact .refl
  | tail _ h ih =>
    exact .tail ih ⟨(S.1 _ _).mp h.1,(S.2 _ _ h.1).trans (congrArg p h.2)⟩

variable [Fintype V] in
lemma oddOrder (t : IsTournament G) : orderOf f % 2 = 1 := by
  have hp := orderOf_pos f
  by_contra h
  let m := orderOf f / 2
  have e : f^m * f^m = 1 := by
    rw [← pow_add, show m + m = orderOf f by dsimp [m]; omega, pow_orderOf_eq_one]
  have e' : f^m = 1 := by
    ext x
    change (f^m) x = x
    by_contra hne
    have r := (powerAction S m).1 x ((f^m) x)
    have w : (f^m) ((f^m) x) = x := congrArg (fun u : Perm V => u x) e
    rw [w] at r
    exact (iff_not_self (r.symm.trans (t.2 x _ (Ne.symm hne))))
  have y := orderOf_le_of_pow_eq_one (by dsimp [m]; omega : 0 < m) e'
  dsimp [m] at y
  omega

variable [Fintype V] in
lemma normalizeAction (t : IsTournament G) : ∃ r : Perm (Fin 3), ((∀ x y, G.Adj x y ↔ G.Adj (f x) (f y)) ∧
      (∀ x y, G.Adj x y → C (f x) (f y) = r (C x y))) ∧ r^3 = 1 := by
  have ho := oddOrder S t
  have h := powerAction S (orderOf f+1)
  rw [pow_succ f, pow_orderOf_eq_one, one_mul] at h
  refine ⟨_,h,?_⟩
  have s : p ^ 6 = 1 := by
    classical
    have l : Fintype.card (Perm (Fin 3)) = 6 := by
      rw [Fintype.card_perm]
      decide
    rw [← l]
    exact pow_card_eq_one
  rw [← pow_mul, show (orderOf f+1)*3 = 6 * ((orderOf f+1)/2) by omega, pow_mul, s, one_pow]

variable [Fintype V] in
lemma back {x : V} {k : Fin 3} (hk : p k = k) (h : ReflTransGen (fun x y => G.Adj x y ∧ C x y = k) x (f x)) :
    ReflTransGen (fun x y => G.Adj x y ∧ C x y = k) (f x) x := by
  have a (n : ℕ) : ReflTransGen (fun x y => G.Adj x y ∧ C x y = k) (f x) ((f ^ (n+1)) x) := by
    induction n with
    | zero => simpa using (ReflTransGen.refl : ReflTransGen (fun x y => G.Adj x y ∧ C x y = k) (f x) (f x))
    | succ n ih =>
      have g := push S ih
      rw [hk] at g
      rw [pow_succ' f (n+1)]
      exact (show ReflTransGen (fun x y => G.Adj x y ∧ C x y = k) (f x) (f (f x)) from hk ▸ push S h).trans g
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (orderOf_pos f))
  have g := a n
  rw [show n+1 = orderOf f from hn.symm,pow_orderOf_eq_one] at g
  exact g

variable [Fintype V] in
lemma connect (t : IsTournament G) (hp : p = 1) (x : V) :
    ∃ k, ReflTransGen (fun x y => G.Adj x y ∧ C x y = k) x (f x) ∧ ReflTransGen (fun x y => G.Adj x y ∧ C x y = k) (f x) x := by
  subst p
  by_cases h : x = f x
  · rw [← h]
    exact ⟨0,.refl,.refl⟩
  by_cases a : G.Adj x (f x)
  · exact ⟨C _ _, .single ⟨a,rfl⟩, back S rfl (.single ⟨a,rfl⟩)⟩
  · have b := (t.2 _ _ (Ne.symm h)).mpr a
    have z : ReflTransGen (fun v w => G.Adj v w ∧ C v w = C (f x) x) (f x) (f.symm (f x)) := by
      rw [symm_apply_apply]
      exact .single ⟨b,rfl⟩
    have d := back (inverseAction S) (by rfl) z
    rw [symm_apply_apply] at d
    exact ⟨_,d,.single ⟨b,rfl⟩⟩
end Permutation

lemma phases_of_move (hp : p^3 = 1) (a : Fin 3) (ha : p a ≠ a) :
    ((∀ i j : ℕ, i%3 = j%3 → (fun i => (p^i) a) i = (fun i => (p^i) a) j) ∧
      (∀ i j : ℕ, i%3 ≠ j%3 → (fun i => (p^i) a) i ≠ (fun i => (p^i) a) j)) := by
  have hx : p (p (p a)) = a := congrArg (fun u : Perm (Fin 3) => u a) hp
  have h1 : p (p a) ≠ p a := fun e => ha (p.injective e)
  have h2 : p (p a) ≠ a := fun e => ha ((congrArg p e).symm.trans hx)
  have r (i : ℕ) : p^i = p^(i%3) := by
    calc
      p^i = p^(i%3+3*(i/3)) := by rw [Nat.mod_add_div]
      _ = p^(i%3) := by rw [pow_add,pow_mul,hp,one_pow,mul_one]
  constructor
  · intro i j h
    dsimp only
    rw [r i,r j,h]
  · intro i j h
    dsimp only
    rw [r i,r j]
    have e : i%3 = 0 ∨ i%3 = 1 ∨ i%3 = 2 := by omega
    have g : j%3 = 0 ∨ j%3 = 1 ∨ j%3 = 2 := by omega
    rcases e with e|e|e <;> rcases g with g|g|g <;>
      first | omega | rw [e,g]
    all_goals simp only [pow_two,pow_one,pow_zero,Perm.one_apply,Perm.mul_apply]
    all_goals first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact ha | exact ha.symm

lemma moves_all (hp : p^3 = 1) {a : Fin 3} (ha : p a ≠ a) (k : Fin 3) : p k ≠ k := by
  have h := phases_of_move hp a ha
  rcases exhaustive h 0 k with rfl|rfl|rfl
  · exact ha
  · exact h.2 2 1 (by decide)
  · exact h.2 3 2 (by decide)

lemma link_three (u : ℕ → V) (q : ℕ → Fin 3) (h : ((∀ i j : ℕ, i%3 = j%3 → q i = q j) ∧
      (∀ i j : ℕ, i%3 ≠ j%3 → q i ≠ q j)))
    (hs : ∀ i, ReflTransGen (fun x y => G.Adj x y ∧ C x y = (q i)) (u i) (u (i+3)) ∧ ReflTransGen (fun x y => G.Adj x y ∧ C x y = (q i)) (u (i+3)) (u i))
    (i j : ℕ) (he : i%3 = j%3) : ReflTransGen (fun x y => G.Adj x y ∧ C x y = (q i)) (u i) (u j) := by
  have b (a t : ℕ) : ReflTransGen (fun x y => G.Adj x y ∧ C x y = (q a)) (u a) (u (a+3*t)) ∧
      ReflTransGen (fun x y => G.Adj x y ∧ C x y = (q a)) (u (a+3*t)) (u a) := by
    induction t with
    | zero =>
      simp only [Nat.mul_zero,Nat.add_zero]
      exact ⟨.refl,.refl⟩
    | succ t ih =>
      have g := hs (a+3*t)
      rw [h.1 (a+3*t) a (by omega)] at g
      rw [show a+3*(t+1) = a+3*t+3 by omega]
      exact ⟨ih.1.trans g.1,g.2.trans ih.2⟩
  rcases le_total i j with r|r
  · have l := (b i ((j-i)/3)).1
    rw [show i+3*((j-i)/3) = j by omega] at l
    exact l
  · have l := (b j ((i-j)/3)).2
    rw [show j+3*((i-j)/3) = i by omega, h.1 j i he.symm] at l
    exact l

section Orbit
variable [Fintype V] (S : ((∀ x y, G.Adj x y ↔ G.Adj (f x) (f y)) ∧
      (∀ x y, G.Adj x y → C (f x) (f y) = p (C x y))))
include S

theorem orbitReturn (t : IsTournament G) (nr : (∀ x y z, G.Adj x y → G.Adj y z → G.Adj z x →
      C x y ≠ C y z → C y z ≠ C z x → C x y ≠ C z x → False)) (x : V) :
    ∃ k, ReflTransGen (fun x y => G.Adj x y ∧ C x y = k) (f x) x := by
  obtain ⟨r,T,hr⟩ := normalizeAction S t
  by_contra! H
  have neq : x ≠ f x := by
    intro h
    exact H 0 (by rw [← h])
  have e : G.Adj x (f x) := (t.2 _ _ neq).mpr fun h => H (C (f x) x) (.single ⟨h,rfl⟩)
  have hm : r (C x (f x)) ≠ C x (f x) :=
    fun h => H _ (back T h (.single ⟨e,rfl⟩))
  let u (i : ℕ) := (f^i) x
  let a (i : ℕ) := (r^i) (C x (f x))
  have ea : ((∀ i j : ℕ, i%3 = j%3 → a i = a j) ∧
      (∀ i j : ℕ, i%3 ≠ j%3 → a i ≠ a j)) := phases_of_move hr _ hm
  obtain ⟨b,hb1,hb2⟩ := connect (powerAction T 3) t hr x
  let q (i : ℕ) := (r^i) b
  have eq : ((∀ i j : ℕ, i%3 = j%3 → q i = q j) ∧
      (∀ i j : ℕ, i%3 ≠ j%3 → q i ≠ q j)) := phases_of_move hr b (moves_all hr hm b)
  have miss (i : ℕ) (k : Fin 3) : ¬ ReflTransGen (fun x y => G.Adj x y ∧ C x y = k) (u (i+1)) (u i) := by
    induction i generalizing k with
    | zero => simpa [u] using H k
    | succ i ih =>
      intro w
      have z := push (inverseAction T) w
      have c (j : ℕ) : f.symm (u (j+1)) = u j := by simp [u,pow_succ' f j]
      rw [c,c] at z
      exact ih _ z
  have edge (i : ℕ) : G.Adj (u i) (u (i+1)) := by
    simpa only [u,pow_succ,Perm.mul_apply] using ((powerAction T i).1 _ _).mp e
  have col (i : ℕ) : C (u i) (u (i+1)) = a i := by
    simpa only [u,a,pow_succ,Perm.mul_apply] using (powerAction T i).2 _ _ e
  have s (i : ℕ) : ReflTransGen (fun x y => G.Adj x y ∧ C x y = (q i)) (u i) (u (i+3)) ∧
      ReflTransGen (fun x y => G.Adj x y ∧ C x y = (q i)) (u (i+3)) (u i) := by
    unfold u q
    rw [pow_add]
    exact ⟨push (powerAction T i) hb1,push (powerAction T i) hb2⟩
  refine layerExclusion (fun i j => G.Adj (u i) (u j)) (fun i j => C (u i) (u j))
      (fun k i j => ReflTransGen (fun x y => G.Adj x y ∧ C x y = k) (u i) (u j)) a q edge col ?_
      (fun _ _ h => .single ⟨h,rfl⟩) (fun h g => h.trans g) miss ?_ ea eq
      (fun i j l => nr _ _ _) (orderOf f) (orderOf_pos f) ?_
  · intro i j hj
    have ne : u (i+2) ≠ u j := by
      intro h
      have y := link_three u q eq s (i+2+1) j (by omega)
      rw [← h] at y
      exact miss _ _ y
    by_cases z : G.Adj (u j) (u (i+2))
    · exact Or.inr z
    · exact Or.inl ((t.2 _ _ ne).mpr z)
  · rintro k i j hj rfl
    exact link_three u q eq s i j hj
  · intro i k
    have z : f^(3 * orderOf f) = 1 := by
      rw [Nat.mul_comm,pow_mul,pow_orderOf_eq_one,one_pow]
    unfold u
    rw [pow_add,z,mul_one]

end Orbit


/- The extremal permutation of misses. We use the deletion argument of
Shen, as presented by Georgakopoulos and Sprüssel, in a form involving
only the union of the three relations. -/
lemma dynamics {V : Type} [Fintype V] (w : V) (D : V → V → Prop)
    (ref : ∀ x, D x x) (bad : ∀ x, ∃ y, ¬ D x y)
    (small : ∀ U : Set V, U.Nonempty → (∃ y, y ∉ U) →
      ∃ x ∈ U, ∀ y ∈ U, D x y) :
    ∃ s : Perm V, (∀ x y, D x y ↔ x ≠ s y) ∧ ∀ y, ∃ i : ℕ, (s^i) w = y := by
  classical
  have chooseNext (y : V) : ∃ x, ∀ z, D x z ↔ z ≠ y := by
    obtain ⟨b,hb⟩ := bad y
    have ne : b ≠ y := by rintro rfl; exact hb (ref _)
    obtain ⟨x,_,dom⟩ := small {z | z ≠ y} ⟨b,ne⟩ ⟨y,by simp⟩
    obtain ⟨v,hv⟩ := bad x
    have e : v = y := by
      by_contra h
      exact hv (dom v h)
    subst v
    exact ⟨x,fun z => ⟨fun d h => hv (h ▸ d), dom z⟩⟩
  choose f hf using chooseNext
  have inj : Function.Injective f := by
    intro a b e
    by_contra h
    have z := (hf a b).mpr (Ne.symm h)
    rw [e] at z
    exact (hf b b).mp z rfl
  let s : Perm V := Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
  have pair (x y : V) : D x y ↔ x ≠ s y := by
    obtain ⟨v,rfl⟩ := s.surjective x
    rw [ne_eq,s.injective.eq_iff]
    exact (hf v y).trans ne_comm
  refine ⟨s,pair,?_⟩
  intro y
  by_contra h
  let U : Set V := Set.range (fun i : ℕ => (s^i) w)
  obtain ⟨x,hx,dom⟩ := small U ⟨w,0,by simp⟩ ⟨y,h⟩
  obtain ⟨i,rfl⟩ := hx
  let j := i+orderOf s-1
  have e : (s^i) w = s ((s^j) w) := by
    change (s^i) w = (s * s^j) w
    have ho := orderOf_pos s
    rw [← pow_succ',show j+1 = i+orderOf s by dsimp [j];omega,
      pow_add,pow_orderOf_eq_one,mul_one]
  exact (pair _ _).mp (dom _ ⟨j,rfl⟩) e


/- In the abstract relations version of Georgakopoulos and Sprüssel,
Proposition 2.8, we only need first differences, even green steps, and
a direct induction forcing all forward arcs of odd length. -/
set_option maxHeartbeats 1800000 in
lemma noTwo {V : Type} [Fintype V] (G : Digraph V) (C : V → V → Fin 3)
    (R : Fin 3 → V → V → Prop) (s : Perm V) (w : V)
    (t : IsTournament G)
    (nr : ∀ x y z, G.Adj x y → G.Adj y z → G.Adj z x →
      C x y ≠ C y z → C y z ≠ C z x → C x y ≠ C z x → False)
    (ref : ∀ k x, R k x x) (tr : ∀ k x y z, R k x y → R k y z → R k x z)
    (map : ∀ x y, G.Adj x y → R (C x y) x y)
    (pairs : ∀ x y, (∃ k, R k x y) ↔ x ≠ s y)
    (u : ℕ → V) (hu : ∀ i, u i = (s^i) w)
    (e : ℕ → Fin 3) (he : ∀ i, C (u i) (u (i+1)) = e i)
    (ne : ∀ i, e i ≠ e (i+1)) (two : ∀ i, e (i+2) = e i) : False := by
  have next (i : ℕ) : u (i+1) = s (u i) := by rw [hu,hu,pow_succ']; rfl
  have miss (i : ℕ) (k : Fin 3) : ¬ R k (u (i+1)) (u i) :=
    fun h => (pairs _ _).mp ⟨k,h⟩ (next i)
  have diff (i : ℕ) : u i ≠ u (i+1) :=
    fun h => miss i 0 (by rw [← h]; exact ref _ _)
  have edges (i : ℕ) : G.Adj (u i) (u (i+1)) :=
    (t.2 _ _ (diff i)).mpr (fun a => miss i _ (map _ _ a))
  have along (i : ℕ) : R (e i) (u i) (u (i+1)) := by
    rw [← he]
    exact map _ _ (edges i)
  have distinct (i : ℕ) : u (i+2) ≠ u i := by
    intro h
    have E := edges (i+1)
    rw [show i+1+1 = i+2 by rfl,h] at E
    exact miss i _ (map _ _ E)
  have three : ∀ a b : Fin 3, a ≠ b → ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by decide
  obtain ⟨g,ha,hb⟩ := three _ _ (ne 0)
  have ng (i : ℕ) : g ≠ e i := by
    induction i using Nat.twoStepInduction with
    | zero => exact ha
    | one => exact hb
    | more i ih _ => rwa [two]
  have palette (i : ℕ) (k : Fin 3) : k = e i ∨ k = e (i+1) ∨ k = g := by
    have a : ∀ x y z d : Fin 3, x ≠ y → z ≠ x → z ≠ y → d = x ∨ d = y ∨ d = z := by decide
    exact a _ _ _ _ (ne i) (ng i) (ng _)
  have backOnly (i : ℕ) (k : Fin 3) (h : R k (u (i+2)) (u i)) : k = g := by
    rcases palette i k with rfl|rfl|hg
    · exact False.elim (miss (i+1) _ (tr _ _ _ _ h (along i)))
    · exact False.elim (miss i _ (tr _ _ _ _ (along (i+1)) h))
    · exact hg
  have backTwo (i : ℕ) : R g (u (i+2)) (u i) := by
    obtain ⟨k,hk⟩ := (pairs (u (i+2)) (u i)).mpr
      (by rw [← next];exact Ne.symm (diff (i+1)))
    rw [← backOnly _ _ hk]
    exact hk
  have backEven (i r : ℕ) : R g (u (i+2*r)) (u i) := by
    induction r with
    | zero => exact ref _ _
    | succ r ih =>
      rw [show i+2*(r+1) = i+2*r+2 by omega]
      exact tr _ _ _ _ (backTwo _) ih
  have per (i : ℕ) : u (i+2*orderOf s) = u i := by
    rw [hu,hu,pow_add,Nat.mul_comm 2,pow_mul,pow_orderOf_eq_one,one_pow,mul_one]
  have even (i r : ℕ) : R g (u i) (u (i+2*r)) := by
    induction r with
    | zero => exact ref _ _
    | succ r ih =>
      let j := i+2*r
      have z := backEven (j+2) (orderOf s-1)
      have hn := orderOf_pos s
      rw [show j+2+2*(orderOf s-1) = j+2*orderOf s by omega, per] at z
      rw [show i+2*(r+1) = j+2 by dsimp [j];omega]
      exact tr _ _ _ _ ih z
  have backThree (i : ℕ) : R (e (i+1)) (u (i+3)) (u i) := by
    obtain ⟨k,h⟩ := (pairs (u (i+3)) (u i)).mpr
      (by rw [← next]; exact distinct (i+1))
    rcases palette i k with rfl|rfl|rfl
    · have z := along (i+2)
      rw [two] at z
      exact False.elim (miss (i+1) _ (tr _ _ _ _ z (tr _ _ _ _ h (along _))))
    · exact h
    · exact False.elim (miss (i+2) _ (tr _ _ _ _ h (even i 1)))
  have chord (i : ℕ) : G.Adj (u (i+1)) (u (i+3)) ∧ C (u (i+1)) (u (i+3)) = g := by
    have h : G.Adj (u (i+1)) (u (i+3)) := by
      apply (t.2 _ _ (Ne.symm (distinct (i+1)))).mpr
      intro rev
      apply nr _ _ _ (edges (i+1)) (edges (i+2)) rev
      all_goals
        simp only [he,backOnly (i+1) _ (map _ _ rev)]
        first | exact ne _ | exact (ng _).symm
    refine ⟨h,?_⟩
    have a := map _ _ h
    rcases palette (i+1) (C (u (i+1)) (u (i+3))) with b|b|b
    · rw [b] at a
      exact False.elim (miss i _ (tr _ _ _ _ a (backThree i)))
    · rw [b] at a
      exact False.elim (miss (i+3) _ (tr _ _ _ _ (backThree (i+1)) a))
    · exact b
  have odd (r : ℕ) : G.Adj (u 0) (u (2*r+1)) := by
    induction r with
    | zero => exact edges 0
    | succ r ih =>
      rw [show 2*(r+1)+1 = 2*r+3 by omega]
      have u1 : C (u 0) (u (2*r+1)) ≠ g := by
        intro h
        have a := map _ _ ih
        rw [h] at a
        exact miss (2*r+1) _ (tr _ _ _ _ (by simpa [Nat.mul_succ] using backEven 0 (r+1)) a)
      have u2 : ¬ R g (u (2*r+3)) (u 0) :=
        fun h => miss (2*r+2) _ (tr _ _ _ _ h (by simpa [Nat.mul_succ] using even 0 (r+1)))
      have hne : u 0 ≠ u (2*r+3) := fun h => u2 (by rw [h]; exact ref _ _)
      apply (t.2 _ _ hne).mpr
      intro rev
      have u3 : C (u (2*r+3)) (u 0) ≠ g := fun h => u2 (h ▸ map _ _ rev)
      apply nr _ _ _ ih (chord (2*r)).1 rev
      · rwa [(chord (2*r)).2]
      · rw [(chord (2*r)).2]
        exact u3.symm
      · intro eq
        have t1 := map _ _ ih
        rw [eq] at t1
        exact u3 (backOnly (2*r+1) _ (tr _ _ _ _ (map _ _ rev) t1))
  have last := odd (orderOf s-1)
  have hn := orderOf_pos s
  let m := 2*(orderOf s-1)+1
  have z : u (m+1) = u 0 := by
    rw [show m+1 = 0+2*orderOf s by dsimp [m];omega,per]
  exact miss m _ (by rw [z]; exact map _ _ last)


/- Minimize first the number of vertices, then the three reachability
relations by inclusion. A candidate can have arbitrary transitive relations,
not just path closures. Every rainbow-free choice of arcs supported on the
minimal relations must realize every required colour across every cut. -/
set_option maxHeartbeats 2000000 in
theorem certificate (impossible : ∀ (V : Type) [Fintype V] (G : Digraph V) (C : V → V → Fin 3)
      (R : Fin 3 → V → V → Prop) (s : Perm V) (w : V),
    IsTournament G →
    (∀ x y z, G.Adj x y → G.Adj y z → G.Adj z x →
      C x y ≠ C y z → C y z ≠ C z x → C x y ≠ C z x → False) →
    (∀ k x, R k x x) → (∀ k x y z, R k x y → R k y z → R k x z) →
    (∀ x y, G.Adj x y → R (C x y) x y) →
    (∀ x y, (∃ k, R k x y) ↔ x ≠ s y) →
    (∀ y, ∃ i : ℕ, (s^i) w = y) →
    (∀ (f : Perm V) (p : Perm (Fin 3)), (∀ x y, G.Adj x y ↔ G.Adj (f x) (f y)) →
      (∀ x y, G.Adj x y → C (f x) (f y) = p (C x y)) → ∀ z, f z ≠ s z) →
    (∀ (T : Digraph V) (d : V → V → Fin 3), IsTournament T →
        (∀ x y z, T.Adj x y → T.Adj y z → T.Adj z x →
          d x y ≠ d y z → d y z ≠ d z x → d x y ≠ d z x → False) →
        (∀ x y, T.Adj x y → R (d x y) x y) →
        ∀ k x y, R k x y → ∀ U : Set V, x ∈ U → y ∉ U →
          ∃ a ∈ U, ∃ b ∉ U, T.Adj a b ∧ d a b = k) →
    False)
    {W : Type} [Fintype W] [Nonempty W] (B : Digraph W) (d : W → W → Fin 3)
    (t : IsTournament B)
    (nrb : ∀ x y z, B.Adj x y → B.Adj y z → B.Adj z x →
        d x y ≠ d y z → d y z ≠ d z x → d x y ≠ d z x → False) :
    ∃ v : W, ∀ w : W, w ≠ v → ∃ k : Fin 3,
      TransGen (fun x y => B.Adj x y ∧ d x y = k) v w := by
  classical
  by_contra! contra
  let good (V : Type) (R : Fin 3 → V → V → Prop) : Prop :=
    (∀ k x, R k x x) ∧
    (∀ k x y z, R k x y → R k y z → R k x z) ∧
    (∀ x, ∃ y, ¬ ∃ k, R k x y) ∧
    ∃ (G : Digraph V) (C : V → V → Fin 3), IsTournament G ∧
        (∀ x y z, G.Adj x y → G.Adj y z → G.Adj z x →
          C x y ≠ C y z → C y z ≠ C z x → C x y ≠ C z x → False) ∧
        (∀ x y, G.Adj x y → R (C x y) x y)
  let Bad (n : ℕ) : Prop :=
    ∃ (V : Type) (_ : Fintype V), Nonempty V ∧ Fintype.card V = n ∧ ∃ R, good V R
  have h : ∃ n, Bad n := by
    refine ⟨Fintype.card W,W,inferInstance,inferInstance,rfl,
      (fun k => ReflTransGen (fun x y => B.Adj x y ∧ d x y = k)), ?_,?_,?_,
      B,d,t,nrb,?_⟩
    · exact fun _ _ => .refl
    · exact fun _ _ _ _ r s => r.trans s
    · intro x
      obtain ⟨y,ne,miss⟩ := contra x
      refine ⟨y,?_⟩
      rintro ⟨k,hk⟩
      exact miss k ((reflTransGen_iff_eq_or_transGen.mp hk).resolve_left ne)
    · exact fun _ _ e => .single ⟨e,rfl⟩
  obtain ⟨V,fin,⟨w⟩,hn,wit⟩ := Nat.find_spec h
  let _ : Fintype V := fin
  let Y : Set (Fin 3 → V → V → Prop) := {R | good V R}
  obtain ⟨R,hR⟩ := (Set.toFinite Y).isPWO.exists_minimal wit
  obtain ⟨ref,tr,bad,G,C,tour,nr,arc⟩ := hR.1
  have small (U : Set V) (hu : U.Nonempty) (out : ∃ y, y ∉ U) :
      ∃ x ∈ U, ∀ y ∈ U, ∃ k, R k x y := by
    by_contra! no
    obtain ⟨a,ha⟩ := out
    have lt : Fintype.card U < Nat.find h := by
      rw [← hn]
      exact Fintype.card_subtype_lt (p := fun v => v ∈ U) ha
    apply Nat.find_min h lt
    let T : Digraph U := ⟨fun x y => G.Adj x.val y.val⟩
    refine ⟨U,inferInstance,hu.to_subtype,rfl,
      (fun k (x y : U) => R k x.val y.val),?_,?_,?_,
      T,(fun x y => C x.val y.val),?_,?_,?_⟩
    · exact fun k x => ref k x.val
    · exact fun k x y z => tr k x.val y.val z.val
    · intro x
      obtain ⟨y,hy,miss⟩ := no x.val x.property
      exact ⟨⟨y,hy⟩,fun ⟨k,hk⟩ => miss k hk⟩
    · exact ⟨fun x => tour.1 _,fun x y ne => tour.2 _ _ (fun e => ne (Subtype.ext e))⟩
    · exact fun _ _ _ => nr _ _ _
    · exact fun _ _ => arc _ _
  obtain ⟨s,miss,cyc⟩ := dynamics w (fun x y => ∃ k, R k x y)
    (fun x => ⟨0,ref _ _⟩) bad small
  apply impossible V G C R s w tour nr ref tr arc miss cyc
  · intro f p F P z hz
    obtain ⟨k,returnPath⟩ := orbitReturn (f:=f) (p:=p) (C:=C) ⟨F,P⟩ tour nr z
    have embed {x y : V} (m : ReflTransGen (fun x y => G.Adj x y ∧ C x y = k) x y) :
        R k x y := by
      induction m with
      | refl => exact ref k _
      | tail _ hn ih =>
        exact tr k _ _ _ ih (hn.2 ▸ arc _ _ hn.1)
    exact (miss _ _).mp ⟨k,embed returnPath⟩ hz
  · intro T D tt rr aa k x y conn U hx hy
    by_contra! block
    let P (j : Fin 3) (v w : V) := R j v w ∧ (j = k → v ∈ U → w ∈ U)
    have le : P ≤ R := fun _ _ _ h => h.1
    have g : good V P := by
      refine ⟨fun j z => ⟨ref _ _,fun _ h => h⟩,?_,?_,T,D,tt,rr,?_⟩
      · intro j a b c hab hbc
        exact ⟨tr _ _ _ _ hab.1 hbc.1,fun h u => hbc.2 h (hab.2 h u)⟩
      · intro a
        obtain ⟨b,m⟩ := bad a
        exact ⟨b,fun ⟨j,l⟩ => m ⟨j,le j _ _ l⟩⟩
      · intro a b edge
        refine ⟨aa _ _ edge,?_⟩
        intro col ha
        by_contra hb
        exact block a ha b hb edge col
    have forced : R ≤ P := hR.2 g le
    exact hy ((forced k x y conn).2 rfl hx)

/-- A repeated colour on adjacent edges, and at least one change. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : Digraph V) (C : V → V → Fin 3)
      (R : Fin 3 → V → V → Prop) (s : Perm V) (w : V),
    IsTournament G →
    (∀ x y z, G.Adj x y → G.Adj y z → G.Adj z x →
      C x y ≠ C y z → C y z ≠ C z x → C x y ≠ C z x → False) →
    (∀ k x, R k x x) → (∀ k x y z, R k x y → R k y z → R k x z) →
    (∀ x y, G.Adj x y → R (C x y) x y) →
    (∀ x y, (∃ k, R k x y) ↔ x ≠ s y) →
    (∀ y, ∃ i : ℕ, (s^i) w = y) →
    (∀ (f : Perm V) (p : Perm (Fin 3)), (∀ x y, G.Adj x y ↔ G.Adj (f x) (f y)) →
      (∀ x y, G.Adj x y → C (f x) (f y) = p (C x y)) → ∀ z, f z ≠ s z) →
    (∀ (T : Digraph V) (d : V → V → Fin 3), IsTournament T →
        (∀ x y z, T.Adj x y → T.Adj y z → T.Adj z x →
          d x y ≠ d y z → d y z ≠ d z x → d x y ≠ d z x → False) →
        (∀ x y, T.Adj x y → R (d x y) x y) →
        ∀ k x y, R k x y → ∀ U : Set V, x ∈ U → y ∉ U →
          ∃ a ∈ U, ∃ b ∉ U, T.Adj a b ∧ d a b = k) →
    let e := fun i : ℕ => C ((s^i) w) ((s^(i+1)) w)
    (∃ i, e i = e (i+1)) → (∃ i, e i ≠ e (i+1)) → False

/-- A proper colour word containing both an ABA and an ABC block. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : Digraph V) (C : V → V → Fin 3)
      (R : Fin 3 → V → V → Prop) (s : Perm V) (w : V),
    IsTournament G →
    (∀ x y z, G.Adj x y → G.Adj y z → G.Adj z x →
      C x y ≠ C y z → C y z ≠ C z x → C x y ≠ C z x → False) →
    (∀ k x, R k x x) → (∀ k x y z, R k x y → R k y z → R k x z) →
    (∀ x y, G.Adj x y → R (C x y) x y) →
    (∀ x y, (∃ k, R k x y) ↔ x ≠ s y) →
    (∀ y, ∃ i : ℕ, (s^i) w = y) →
    (∀ (f : Perm V) (p : Perm (Fin 3)), (∀ x y, G.Adj x y ↔ G.Adj (f x) (f y)) →
      (∀ x y, G.Adj x y → C (f x) (f y) = p (C x y)) → ∀ z, f z ≠ s z) →
    (∀ (T : Digraph V) (d : V → V → Fin 3), IsTournament T →
        (∀ x y z, T.Adj x y → T.Adj y z → T.Adj z x →
          d x y ≠ d y z → d y z ≠ d z x → d x y ≠ d z x → False) →
        (∀ x y, T.Adj x y → R (d x y) x y) →
        ∀ k x y, R k x y → ∀ U : Set V, x ∈ U → y ∉ U →
          ∃ a ∈ U, ∃ b ∉ U, T.Adj a b ∧ d a b = k) →
    let e := fun i : ℕ => C ((s^i) w) ((s^(i+1)) w)
    (∀ i, e i ≠ e (i+1)) → (∃ i, e i = e (i+2)) →
    (∃ i, e i ≠ e (i+2)) → False

/-- An ABCABC word where every assignment of distinct colours to the
three layers fails to connect some layer in its assigned colour. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : Digraph V) (C : V → V → Fin 3)
      (R : Fin 3 → V → V → Prop) (s : Perm V) (w : V),
    IsTournament G →
    (∀ x y z, G.Adj x y → G.Adj y z → G.Adj z x →
      C x y ≠ C y z → C y z ≠ C z x → C x y ≠ C z x → False) →
    (∀ k x, R k x x) → (∀ k x y z, R k x y → R k y z → R k x z) →
    (∀ x y, G.Adj x y → R (C x y) x y) →
    (∀ x y, (∃ k, R k x y) ↔ x ≠ s y) →
    (∀ y, ∃ i : ℕ, (s^i) w = y) →
    (∀ (f : Perm V) (p : Perm (Fin 3)), (∀ x y, G.Adj x y ↔ G.Adj (f x) (f y)) →
      (∀ x y, G.Adj x y → C (f x) (f y) = p (C x y)) → ∀ z, f z ≠ s z) →
    (∀ (T : Digraph V) (d : V → V → Fin 3), IsTournament T →
        (∀ x y z, T.Adj x y → T.Adj y z → T.Adj z x →
          d x y ≠ d y z → d y z ≠ d z x → d x y ≠ d z x → False) →
        (∀ x y, T.Adj x y → R (d x y) x y) →
        ∀ k x y, R k x y → ∀ U : Set V, x ∈ U → y ∉ U →
          ∃ a ∈ U, ∃ b ∉ U, T.Adj a b ∧ d a b = k) →
    let e := fun i : ℕ => C ((s^i) w) ((s^(i+1)) w)
    (∀ i j, e i = e j ↔ i%3 = j%3) →
    (∀ q : ℕ → Fin 3, (∀ i j, q i = q j ↔ i%3 = j%3) →
       ∃ i j, i%3 = j%3 ∧ ¬ R (q i) ((s^i) w) ((s^j) w)) → False

lemma period_three (e : ℕ → Fin 3) (h : ∀ i, e i ≠ e (i+1))
    (h' : ∀ i, e i ≠ e (i+2)) : ∀ i j, e i = e j ↔ i%3 = j%3 := by
  have r (i : ℕ) : e (i+3) = e i := by
    have all : ∀ a b c d : Fin 3, a ≠ b → a ≠ c → b ≠ c → b ≠ d → c ≠ d → d = a := by
      intro a b c d ab ac bc bd cd
      have q : ∀ x y z k : Fin 3, x ≠ y → x ≠ z → y ≠ z → k = x ∨ k = y ∨ k = z := by decide
      exact (q _ _ _ _ ab ac bc).resolve_right (not_or.mpr ⟨bd.symm,cd.symm⟩)
    exact all _ _ _ _ (h i) (h' i) (h (i+1)) (h' (i+1)) (h (i+2))
  have z (i : ℕ) : e i = e (i%3) := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hi : i < 3
      · rw [Nat.mod_eq_of_lt hi]
      have eq := r (i-3)
      rw [show i - 3 + 3 = i by omega] at eq
      rw [eq,ih (i-3) (by omega),show (i-3)%3 = i%3 by omega]
  intro i j
  rw [z i,z j]
  have a : i%3 = 0 ∨ i%3 = 1 ∨ i%3 = 2 := by omega
  have b : j%3 = 0 ∨ j%3 = 1 ∨ j%3 = 2 := by omega
  have n1 : e 0 ≠ e 1 := h 0
  have n2 : e 0 ≠ e 2 := h' 0
  have n3 : e 1 ≠ e 2 := h 1
  rcases a with a|a|a <;> rcases b with b|b|b <;>
    simp [a,b,n1,n2,n3,n1.symm,n2.symm,n3.symm]

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 →
    OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R1_H2_R1_H2_R1.H2 := by
  classical
  intro same mixed period W _ _ B d t _ _
  by_cases rainbow : ∃ a b c : W, B.Adj a b ∧ B.Adj b c ∧ B.Adj c a ∧
        d a b ≠ d b c ∧ d b c ≠ d c a ∧ d a b ≠ d c a
  · exact Or.inl rainbow
  apply Or.inr
  have nrb := fun x y z a b c m n l => rainbow ⟨x,y,z,a,b,c,m,n,l⟩
  apply certificate _ B d t nrb
  intro V _ G C R s w tour nr ref tr arc pair cyc asym rigid
  let u (i : ℕ) := (s^i) w
  let e (i : ℕ) := C (u i) (u (i+1))
  have step (i : ℕ) : u (i+1) = s (u i) := by simp only [u,pow_succ',Perm.mul_apply]
  have miss (i : ℕ) (k : Fin 3) : ¬ R k (u (i+1)) (u i) :=
    fun h => (pair _ _).mp ⟨k,h⟩ (step i)
  have adj (i : ℕ) : G.Adj (u i) (u (i+1)) := by
    have ne : u i ≠ u (i+1) := fun h => miss i 0 (by rw [← h];exact ref _ _)
    exact (tour.2 _ _ ne).mpr fun h => miss i _ (arc _ _ h)
  have eq (i : ℕ) : C (u i) (u (i+1)) = e i := rfl
  have change : ∃ i, e i ≠ e (i+1) := by
    by_contra! h
    have m (i : ℕ) : e i = e 0 := by
      induction i with
      | zero => rfl
      | succ i ih => exact (h i).symm.trans ih
    have back (r : ℕ) : R (e 0) (u 1) (u (r+1)) := by
      induction r with
      | zero => exact ref _ _
      | succ r ih =>
        have z := arc _ _ (adj (r+1))
        rw [eq,m] at z
        exact tr _ _ _ _ ih z
    have y := back (orderOf s - 1)
    have pp : u (orderOf s) = u 0 := by simp [u]
    rw [Nat.sub_add_cancel (orderOf_pos s),pp] at y
    exact miss 0 _ y
  by_cases duplicate : ∃ i, e i = e (i+1)
  · exact same V G C R s w tour nr ref tr arc pair cyc asym rigid duplicate change
  push Not at duplicate
  by_cases aba : ∃ i, e i = e (i+2)
  · have abc : ∃ i, e i ≠ e (i+2) := by
      by_contra! all
      exact noTwo G C R s w tour nr ref tr arc pair u (fun _ => rfl) e eq duplicate
        (fun i => (all i).symm)
    exact mixed V G C R s w tour nr ref tr arc pair cyc asym rigid duplicate aba abc
  push Not at aba
  have word := period_three e duplicate aba
  apply period V G C R s w tour nr ref tr arc pair cyc asym rigid word
  intro q phase
  by_contra! conn
  refine layerExclusion (fun i j => G.Adj (u i) (u j)) (fun i j => C (u i) (u j))
    (fun k i j => R k (u i) (u j)) e q adj eq ?_ (fun _ _ => arc _ _)
    (fun h g => tr _ _ _ _ h g) miss ?_ ?_ ?_ (fun _ _ _ => nr _ _ _)
    (orderOf s) (orderOf_pos s) ?_
  · intro i j hj
    have ne : u (i+2) ≠ u j := by
      intro h
      have y : R (q (i+2+1)) (u (i+2+1)) (u j) := conn (i+2+1) j (by omega)
      rw [← h] at y
      exact miss _ _ y
    exact or_iff_not_imp_right.mpr (tour.2 _ _ ne).mpr
  · rintro _ i j h rfl
    exact conn i j h
  · exact ⟨fun i j => (word i j).mpr,fun i j => mt (word i j).mp⟩
  · exact ⟨fun i j => (phase i j).mpr,fun i j => mt (phase i j).mp⟩
  · intro i k
    have pp : u (i+3*orderOf s) = u i := by
      unfold u
      rw [pow_add,Nat.mul_comm 3,pow_mul,pow_orderOf_eq_one,one_pow,mul_one]
    rw [pp]
    exact ref _ _

end OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R1_H2_R1_H2_R1_H2_R2
