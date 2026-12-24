import OMAStatements.S_mo_331413
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Tactic.Abel

open OMA.S_mo_331413

namespace OMA.P_mo_331413

abbrev groupOf {A : Type} {add : A → A → A} {neg : A → A} {z : A}
    (h : IsAbGroup A add neg z) : AddCommGroup A :=
  letI : Add A := ⟨add⟩
  letI : Neg A := ⟨neg⟩
  letI : Zero A := ⟨z⟩
  { AddGroup.ofLeftAxioms h.1 h.2.2.1 h.2.2.2 with add_comm := h.2.1 }

theorem twoTermId {G : Type} (z : G) : IsAcyclic (twoTermZero z) (twoTermDiff z id) := by
  refine ⟨fun x => ⟨x, rfl⟩, ?_⟩
  intro n x hx
  cases n with
  | zero => exact ⟨(), hx.symm⟩
  | succ n =>
    cases n <;> cases x <;> exact ⟨(), rfl⟩

theorem cone (A B : Nat → Type)
    (addA : ∀ n, A n → A n → A n) (negA : ∀ n, A n → A n) (zeroA : ∀ n, A n)
    (dA : ∀ n, A (n + 1) → A n)
    (addB : ∀ n, B n → B n → B n) (negB : ∀ n, B n → B n) (zeroB : ∀ n, B n)
    (dB : ∀ n, B (n + 1) → B n) (f : ∀ n, A n → B n)
    (ha : IsChainComplex A addA negA zeroA dA) (hb : IsChainComplex B addB negB zeroB dB)
    (hf : IsChainMap addA addB dA dB f) :
    (∀ n (x : coneObj A B (n + 2)), coneDiff addB negA dA dB f n
      (coneDiff addB negA dA dB f (n + 1) x) = coneZero zeroA zeroB n) ∧
    (IsQuasiIso addB negB zeroA zeroB dA dB f ↔
      IsAcyclic (coneZero zeroA zeroB) (coneDiff addB negA dA dB f)) := by
  letI (n : Nat) : AddCommGroup (A n) := groupOf (ha.1 n)
  letI (n : Nat) : AddCommGroup (B n) := groupOf (hb.1 n)
  let D (n : Nat) : A (n + 1) →+ A n := AddMonoidHom.mk' (dA n) (ha.2.1 n)
  let E (n : Nat) : B (n + 1) →+ B n := AddMonoidHom.mk' (dB n) (hb.2.1 n)
  let F (n : Nat) : A n →+ B n := AddMonoidHom.mk' (f n) (hf.1 n)
  have comm (n) (a : A (n + 1)) : F n (D n a) = E n (F (n + 1) a) := hf.2 n a
  have sqA (n) (a : A (n + 2)) : D n (D (n + 1) a) = 0 := ha.2.2 n a
  have sqB (n) (b : B (n + 2)) : E n (E (n + 1) b) = 0 := hb.2.2 n b
  refine ⟨?_, ?_⟩
  · have cancel (n) (a : A (n + 1)) (b : B (n + 2)) :
        F n (-D n a) + E n (F (n + 1) a + E (n + 1) b) = 0 := by
      rw [map_neg, map_add, sqB, add_zero, comm, neg_add_cancel]
    intro n x
    cases n with
    | zero => exact cancel 0 x.1 x.2
    | succ n =>
      refine Prod.ext ?_ (cancel (n + 1) x.1 x.2)
      change -D n (-D (n + 1) x.1) = 0
      simp [map_neg, sqA]
  constructor
  · rintro ⟨inj₀, inj, surj₀, surj⟩
    have lift (n) (a : A n) (b : B (n + 1)) (h : F n a + E n b = 0)
        (c : A (n + 1)) (hc : D n c = a) :
        ∃ t : A (n + 1), ∃ u : B (n + 2), -D n t = a ∧ F (n + 1) t + E (n + 1) u = b := by
      have hz : E n (b + F (n + 1) c) = 0 := by
        rw [map_add, ← comm, hc, add_comm, h]
      obtain ⟨t, u, ht, hu⟩ := surj n (b + F (n + 1) c) hz
      change D n t = 0 at ht
      change b + F (n + 1) c + -F (n + 1) t = E (n + 1) u at hu
      refine ⟨t - c, u, ?_, ?_⟩
      · rw [map_sub, ht, zero_sub, neg_neg, hc]
      · rw [map_sub, ← hu]
        abel
    have boundary (n) (a : A n) (b : B (n + 1)) (h : F n a + E n b = 0) :
        ∃ v : B (n + 1), F n a = E n v :=
      ⟨-b, by rw [map_neg]; exact eq_neg_of_add_eq_zero_left h⟩
    constructor
    · intro b
      change B 0 at b
      obtain ⟨a, u, hu⟩ := surj₀ b
      change b + -F 0 a = E 0 u at hu
      refine ⟨(a, u), ?_⟩
      change F 0 a + E 0 u = b
      rw [← hu]
      abel
    · intro n x hx
      cases n with
      | zero =>
        obtain ⟨c, hc⟩ := inj₀ x.1 (boundary 0 x.1 x.2 hx)
        obtain ⟨t, u, ht, hu⟩ := lift 0 x.1 x.2 hx c hc.symm
        exact ⟨(t, u), Prod.ext ht hu⟩
      | succ n =>
        have h₁ : -D n x.1 = 0 := congrArg Prod.fst hx
        have h₂ : F (n + 1) x.1 + E (n + 1) x.2 = 0 := congrArg Prod.snd hx
        obtain ⟨c, hc⟩ := inj n x.1 (neg_eq_zero.mp h₁) (boundary _ _ _ h₂)
        obtain ⟨t, u, ht, hu⟩ := lift _ _ _ h₂ c hc.symm
        exact ⟨(t, u), Prod.ext ht hu⟩
  · rintro ⟨surj, exactness⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro a ⟨b, hb'⟩
      change F 0 a = E 0 b at hb'
      obtain ⟨x, hx⟩ := exactness 0 (a, -b) (show F 0 a + E 0 (-b) = 0 by
        rw [map_neg, hb', add_neg_cancel])
      exact ⟨-x.1, (map_neg (D 0) x.1).trans (congrArg Prod.fst hx) |>.symm⟩
    · rintro n a h ⟨b, hb'⟩
      change D n a = 0 at h
      change F (n + 1) a = E (n + 1) b at hb'
      obtain ⟨x, hx⟩ := exactness (n + 1) (a, -b) (Prod.ext
        (show -D n a = 0 by rw [h, neg_zero])
        (show F (n + 1) a + E (n + 1) (-b) = 0 by rw [map_neg, hb', add_neg_cancel]))
      exact ⟨-x.1, (map_neg (D (n + 1)) x.1).trans (congrArg Prod.fst hx) |>.symm⟩
    · intro b
      obtain ⟨x, hx⟩ := surj b
      change F 0 x.1 + E 0 x.2 = b at hx
      refine ⟨x.1, x.2, ?_⟩
      change b + -F 0 x.1 = E 0 x.2
      rw [← hx]
      abel
    · intro n b h
      change E n b = 0 at h
      have cycle : coneDiff addB negA dA dB f n (0, b) = coneZero zeroA zeroB n := by
        cases n with
        | zero => exact (show F 0 0 + E 0 b = 0 by simp [h])
        | succ n =>
          change (-D n 0, F (n + 1) 0 + E (n + 1) b) = (0, 0)
          apply Prod.ext <;> simp [h]
      obtain ⟨x, hx⟩ := exactness n (0, b) cycle
      have h₁ : -D n x.1 = 0 := congrArg Prod.fst hx
      have h₂ : F (n + 1) x.1 + E (n + 1) x.2 = b := congrArg Prod.snd hx
      have hz : D n x.1 = 0 := neg_eq_zero.mp h₁
      refine ⟨x.1, x.2, ?_, ?_⟩
      · exact hz
      · change b + -F (n + 1) x.1 = E (n + 1) x.2
        rw [← h₂]
        abel

end OMA.P_mo_331413

open OMA.P_mo_331413

theorem OMA.solution : type_of% @OMA.S_mo_331413.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, cone⟩⟩
  · intro A add neg z dh dv hg hh hv hhh hvv hhv
    letI := groupOf hg
    change ∀ x y : A, dh (x + y) = dh x + dh y at hh
    change ∀ x y : A, dv (x + y) = dv x + dv y at hv
    change ∀ x, dh (dh x) = 0 at hhh
    change ∀ x, dv (dv x) = 0 at hvv
    refine ⟨fun x => ?_, fun h x => ?_⟩
    · change dh (dh x + dv x) + dv (dh x + dv x) = 0
      rw [hh, hv, hhh, hvv]
      simp only [zero_add, add_zero]
      exact hhv x
    · change ∀ x, dv x = 0 at h
      change dh x + dv x = dh x
      rw [h]
      exact add_zero _
  · intro C add neg z dh dv hg hh hc p q x
    letI (i j : Nat) := groupOf (hg i j)
    let H : C (p+1) q →+ C p q := AddMonoidHom.mk' (dh p q) (hh p q)
    change H (signAct Neg.neg (p+1) (dv (p+1) q x)) +
      signAct Neg.neg p (dv p q (dh p (q+1) x)) = 0
    have he : H (dv (p+1) q x) = dv p q (dh p (q+1) x) := hc p q x
    by_cases h : p % 2 = 0
    · have h' : (p+1) % 2 ≠ 0 := by omega
      simp [signAct, h, h', he]
    · have h' : (p+1) % 2 = 0 := by omega
      simp [signAct, h, h', he]
  · intro R N M T add neg z ar al dr dn dm en er tens hg bal hn hm deg n r m
    letI := groupOf hg
    rw [hn, hm, deg, bal (dn n), bal n (dr r), bal n r]
    let a := tens (dn n) (al r m)
    let b := tens n (al (dr r) m)
    let c := tens n (al r (dm m))
    change (a + signAct Neg.neg (en n) b) + signAct Neg.neg (en n + er r) c =
      a + signAct Neg.neg (en n) (b + signAct Neg.neg (er r) c)
    have e : (en n + er r) % 2 = 0 ↔ (en n % 2 = 0 ↔ er r % 2 = 0) := by
      rw [Nat.add_mod]
      have hn' : en n % 2 = 0 ∨ en n % 2 = 1 := by omega
      have hr' : er r % 2 = 0 ∨ er r % 2 = 1 := by omega
      rcases hn' with h | h <;> rcases hr' with k | k <;> simp [h, k]
    by_cases h : en n % 2 = 0 <;> by_cases k : er r % 2 = 0 <;>
      simp [signAct, h, k, e, neg_add_rev] <;> abel
  · exact twoTermId _
  · exact ⟨(1 : Int), show (1 : Int) ≠ 0 by decide⟩
  · exact ⟨(1 : Int), show (1 : Int) ≠ 0 by decide⟩
  · exact twoTermId _
  · intro n x
    cases n with
    | zero => rfl
    | succ n => cases n <;> rfl
  · exact ⟨(1 : Fin 2), fun _ => show (0 : Fin 2) ≠ 1 by decide⟩
  · exact ⟨(1 : Fin 2), rfl, fun _ => show (0 : Fin 2) ≠ 1 by decide⟩
  · intro A B addA negA zeroA dA addB negB zeroB dB f g s ha hb hs h
    letI (n : Nat) := groupOf (ha n)
    letI (n : Nat) := groupOf (hb n)
    let S (n : Nat) : A n →+ B (n + 1) := AddMonoidHom.mk' (s n) (h n)
    refine ⟨fun x => ⟨s 0 x, hs.1 x⟩, fun n x hx => ⟨s (n + 1) x, ?_⟩⟩
    have he := hs.2 n x
    rw [hx] at he
    change _ = _ + S n 0 at he
    simpa using he
