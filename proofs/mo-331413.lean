import OMAStatements.S_mo_331413
import Mathlib.Tactic

open OMA.S_mo_331413

namespace OMA.Mo331413

variable {G : Type} {a : G → G → G} {v : G → G} {z : G}

private theorem zeroRight (H : IsAbGroup G a v z) (x : G) : a x z = x :=
  (H.2.1 x z).trans (H.2.2.1 x)

private theorem negRight (H : IsAbGroup G a v z) (x : G) : a x (v x) = z :=
  (H.2.1 x (v x)).trans (H.2.2.2 x)

private theorem eqNeg (H : IsAbGroup G a v z) {x y : G} (h : a x y = z) : x = v y := by
  calc
    x = a x z := (zeroRight H x).symm
    _ = a x (a y (v y)) := by rw [negRight H]
    _ = a (a x y) (v y) := (H.1 _ _ _).symm
    _ = v y := by rw [h, H.2.2.1]

private theorem negZero (H : IsAbGroup G a v z) : v z = z :=
  (eqNeg H (H.2.2.1 z)).symm

private theorem negNeg (H : IsAbGroup G a v z) (x : G) : v (v x) = x :=
  (eqNeg H (negRight H x)).symm

private theorem negAdd (H : IsAbGroup G a v z) (x y : G) :
    v (a x y) = a (v x) (v y) := by
  symm
  apply eqNeg H
  rw [H.1, ← H.1 (v y) x y, H.2.1 (v y) x, H.1 x (v y) y,
    H.2.2.2, zeroRight H, H.2.2.2]

private theorem cancelNeg (H : IsAbGroup G a v z) (x y : G) :
    a (v x) (a x y) = y := by
  rw [← H.1, H.2.2.2, H.2.2.1]

private theorem restore (H : IsAbGroup G a v z) {x y w : G}
    (h : a x (v y) = w) : a y w = x := by
  rw [← h, H.2.1 x (v y), ← H.1, negRight H, H.2.2.1]

private theorem subtract (H : IsAbGroup G a v z) {x y w : G}
    (h : a y w = x) : a x (v y) = w := by
  rw [← h, H.2.1 (a y w) (v y), cancelNeg H]

variable {K : Type} {b : K → K → K} {u : K → K} {w : K} {f : G → K}

private theorem mapZero (H : IsAbGroup G a v z) (J : IsAbGroup K b u w)
    (hf : IsAbHom a b f) : f z = w := by
  have hh := congrArg (b (u (f z))) (hf z z)
  rw [H.2.2.1, J.2.2.2, ← J.1, J.2.2.2, J.2.2.1] at hh
  exact hh.symm

private theorem mapNeg (H : IsAbGroup G a v z) (J : IsAbGroup K b u w)
    (hf : IsAbHom a b f) (x : G) : f (v x) = u (f x) := by
  apply eqNeg J
  rw [← hf, H.2.2.2, mapZero H J hf]

private theorem signSum (H : IsAbGroup G a v z) (i j : Nat) (x : G) :
    signAct v (i + j) x = signAct v i (signAct v j x) := by
  by_cases hi : i % 2 = 0 <;> by_cases hj : j % 2 = 0
  · have h : (i + j) % 2 = 0 := by omega
    simp [signAct, h, hi, hj]
  · have h : (i + j) % 2 ≠ 0 := by omega
    simp [signAct, h, hi, hj]
  · have h : (i + j) % 2 ≠ 0 := by omega
    simp [signAct, h, hi, hj]
  · have h : (i + j) % 2 = 0 := by omega
    simp [signAct, h, hi, hj, negNeg H]

private theorem signAdd (H : IsAbGroup G a v z) (i : Nat) (x y : G) :
    signAct v i (a x y) = a (signAct v i x) (signAct v i y) := by
  by_cases hi : i % 2 = 0 <;> simp [signAct, hi, negAdd H]

private theorem twoAcyclic {G : Type} (z : G) :
    IsAcyclic (twoTermZero z) (twoTermDiff z id) := by
  constructor
  · intro x
    exact ⟨x, rfl⟩
  · intro n
    cases n with
    | zero =>
        intro x hx
        exact ⟨(), hx.symm⟩
    | succ n =>
        intro x _
        cases n <;> exact ⟨(), Subsingleton.elim (α := Unit) _ _⟩

private theorem coneTheorem
    {A B : Nat → Type}
    {a : ∀ n, A n → A n → A n} {v : ∀ n, A n → A n}
    {z : ∀ n, A n} {d : ∀ n, A (n + 1) → A n}
    {b : ∀ n, B n → B n → B n} {u : ∀ n, B n → B n}
    {w : ∀ n, B n} {e : ∀ n, B (n + 1) → B n} {f : ∀ n, A n → B n}
    (HA : IsChainComplex A a v z d) (HB : IsChainComplex B b u w e)
    (hf : IsChainMap a b d e f) :
    (∀ n (x : coneObj A B (n + 2)),
      coneDiff b v d e f n (coneDiff b v d e f (n + 1) x) = coneZero z w n) ∧
    (IsQuasiIso b u z w d e f ↔ IsAcyclic (coneZero z w) (coneDiff b v d e f)) := by
  have squareB (n : Nat) (x : A (n + 1)) (y : B (n + 2)) :
      b n (f n (v n (d n x))) (e n (b (n + 1) (f (n + 1) x) (e (n + 1) y))) =
        w n := by
    rw [mapNeg (HA.1 n) (HB.1 n) (hf.1 n), HB.2.1, HB.2.2, zeroRight (HB.1 n),
      hf.2, (HB.1 n).2.2.2]
  constructor
  · intro n x
    cases n with
    | zero => exact squareB 0 x.1 x.2
    | succ n =>
        change (v n (d n (v (n + 1) (d (n + 1) x.1))), _) = (z n, w (n + 1))
        apply Prod.ext
        · change v n (d n (v (n + 1) (d (n + 1) x.1))) = z n
          rw [mapNeg (HA.1 (n + 1)) (HA.1 n) (HA.2.1 n), HA.2.2, negNeg (HA.1 n)]
        · exact squareB (n + 1) x.1 x.2
  constructor
  · intro q
    have fill (n : Nat) (x : A n) (y : B (n + 1))
        (hxy : b n (f n x) (e n y) = w n)
        (lift : (∃ t : B (n + 1), f n x = e n t) → ∃ t : A (n + 1), x = d n t) :
        ∃ p : coneObj A B (n + 2), coneDiff b v d e f (n + 1) p = (x, y) := by
      obtain ⟨t, ht⟩ := lift ⟨u (n + 1) y, by
        rw [mapNeg (HB.1 (n + 1)) (HB.1 n) (HB.2.1 n)]
        exact eqNeg (HB.1 n) hxy⟩
      have hz : e n (b (n + 1) y (f (n + 1) t)) = w n := by
        rw [HB.2.1, ← hf.2, ← ht, (HB.1 n).2.1]
        exact hxy
      obtain ⟨c, s, hc, hs⟩ := q.2.2.2 n _ hz
      have hsum : b (n + 1) (f (n + 1) c) (e (n + 1) s) =
          b (n + 1) y (f (n + 1) t) := restore (HB.1 (n + 1)) hs
      refine ⟨(a (n + 1) (v (n + 1) t) c, s), Prod.ext ?_ ?_⟩
      · change v n (d n (a (n + 1) (v (n + 1) t) c)) = x
        rw [HA.2.1, hc, zeroRight (HA.1 n),
          mapNeg (HA.1 (n + 1)) (HA.1 n) (HA.2.1 n), negNeg (HA.1 n), ← ht]
      · change b (n + 1) (f (n + 1) (a (n + 1) (v (n + 1) t) c)) (e (n + 1) s) = y
        rw [hf.1, mapNeg (HA.1 (n + 1)) (HB.1 (n + 1)) (hf.1 (n + 1)),
          (HB.1 (n + 1)).1, hsum, (HB.1 (n + 1)).2.1 y, cancelNeg (HB.1 (n + 1))]
    refine ⟨?_, ?_⟩
    · intro y
      obtain ⟨x, t, ht⟩ := q.2.2.1 y
      exact ⟨(x, t), restore (HB.1 0) ht⟩
    · intro n p hp
      cases n with
      | zero => exact fill 0 p.1 p.2 hp (q.1 p.1)
      | succ n =>
          have hl : v n (d n p.1) = z n := congrArg Prod.fst hp
          have hr : b (n + 1) (f (n + 1) p.1) (e (n + 1) p.2) = w (n + 1) :=
            congrArg Prod.snd hp
          have hd : d n p.1 = z n := by
            simpa only [negNeg (HA.1 n), negZero (HA.1 n)] using congrArg (v n) hl
          exact fill (n + 1) p.1 p.2 hr (q.2.1 n p.1 hd)
  · intro h
    have lift (n : Nat) (x : A n) (y : B (n + 1))
        (hp : coneDiff b v d e f n (x, u (n + 1) y) = coneZero z w n) :
        ∃ t : A (n + 1), x = d n t := by
      obtain ⟨p, hp'⟩ := h.2 n (x, u (n + 1) y) hp
      have hl : v n (d n p.1) = x := congrArg Prod.fst hp'
      exact ⟨v (n + 1) p.1, hl.symm.trans (mapNeg (HA.1 (n + 1)) (HA.1 n) (HA.2.1 n) p.1).symm⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy⟩ := hx
      apply lift 0 x y
      change b 0 (f 0 x) (e 0 (u 1 y)) = w 0
      rw [hy, mapNeg (HB.1 1) (HB.1 0) (HB.2.1 0), negRight (HB.1 0)]
    · intro n x hx hxy
      obtain ⟨y, hy⟩ := hxy
      apply lift (n + 1) x y
      change (v n (d n x), b (n + 1) (f (n + 1) x) (e (n + 1) (u (n + 2) y))) =
        (z n, w (n + 1))
      rw [hx, negZero (HA.1 n), hy,
        mapNeg (HB.1 (n + 2)) (HB.1 (n + 1)) (HB.2.1 (n + 1)), negRight (HB.1 (n + 1))]
    · intro y
      obtain ⟨p, hp⟩ := h.1 y
      exact ⟨p.1, p.2, subtract (HB.1 0) hp⟩
    · intro n y hy
      have hp : coneDiff b v d e f n (z n, y) = coneZero z w n := by
        cases n with
        | zero =>
            change b 0 (f 0 (z 0)) (e 0 y) = w 0
            rw [mapZero (HA.1 0) (HB.1 0) (hf.1 0), (HB.1 0).2.2.1, hy]
        | succ n =>
            change (v n (d n (z (n + 1))), b (n + 1) (f (n + 1) (z (n + 1))) (e (n + 1) y)) =
              (z n, w (n + 1))
            rw [mapZero (HA.1 (n + 1)) (HA.1 n) (HA.2.1 n), negZero (HA.1 n),
              mapZero (HA.1 (n + 1)) (HB.1 (n + 1)) (hf.1 (n + 1)), (HB.1 (n + 1)).2.2.1, hy]
      obtain ⟨p, hpp⟩ := h.2 n (z n, y) hp
      have hl : v n (d n p.1) = z n := congrArg Prod.fst hpp
      have hr : b (n + 1) (f (n + 1) p.1) (e (n + 1) p.2) = y := congrArg Prod.snd hpp
      refine ⟨p.1, p.2, ?_, subtract (HB.1 (n + 1)) hr⟩
      simpa only [negNeg (HA.1 n), negZero (HA.1 n)] using congrArg (v n) hl

end OMA.Mo331413

open OMA.Mo331413

theorem OMA.solution : type_of% @OMA.S_mo_331413.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro G a v z dh dv H hh hv hhh hvv hanti
    constructor
    · intro x
      change a (dh (a (dh x) (dv x))) (dv (a (dh x) (dv x))) = z
      rw [hh, hv, hhh, hvv, H.2.2.1, zeroRight H, hanti]
    · intro hz x
      change a (dh x) (dv x) = dh x
      rw [hz, zeroRight H]
  · intro C a v z dh dv H hh hc p q x
    by_cases hp : p % 2 = 0
    · have hp' : (p + 1) % 2 ≠ 0 := by omega
      simp only [signAct, if_pos hp, if_neg hp',
        mapNeg (H (p + 1) q) (H p q) (hh p q), hc, (H p q).2.2.2]
    · have hp' : (p + 1) % 2 = 0 := by omega
      simp only [signAct, if_neg hp, if_pos hp', hc, negRight (H p q)]
  · intro R N M T a v z actR actL dR dN dM degN degR tens H bal hN hM hdeg n r m
    rw [hN, hdeg, signSum H, hM, signAdd H, ← H.1]
    rw [bal (dN n) r m, bal n (dR r) m, bal n r (dM m)]
  · refine ⟨twoAcyclic 0, ⟨(1 : Int), ?_⟩, ⟨(1 : Int), ?_⟩⟩ <;>
      (change (1 : Int) ≠ 0; decide)
  · refine ⟨twoAcyclic 0, ?_, ⟨(1 : Fin 2), ?_⟩, ⟨(1 : Fin 2), rfl, ?_⟩⟩
    · intro n x
      cases n with
      | zero => rfl
      | succ n => cases n <;> rfl
    · intro y
      change (0 : Fin 2) ≠ 1
      decide
    · intro y
      change (0 : Fin 2) ≠ 1
      decide
  · intro A B a v z d b u w e f g s HA HB hs hsadd
    refine ⟨fun x => ⟨s 0 x, hs.1 x⟩, ?_⟩
    intro n x hx
    refine ⟨s (n + 1) x, ?_⟩
    rw [hs.2 n x, hx, mapZero (HA n) (HB (n + 1)) (hsadd n), zeroRight (HB (n + 1))]
  · intro A B a v z d b u w e f HA HB hf
    exact coneTheorem HA HB hf
