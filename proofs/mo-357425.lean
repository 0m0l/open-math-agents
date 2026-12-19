import OMAStatements.S_mo_357425
import Mathlib

-- Problem: mo-357425
-- Upstream: https://mathoverflow.net/questions/357425
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_357425
namespace OMA.Aux_mo_357425

theorem transfer :
    ∀ (A H : Type) [AddCommGroup A] [AddCommGroup H]
      (μ : A → A → A) (d σ h : A → A) (σH : H → H) (i : H → A) (p : A → H),
      (∀ x y z, μ (x + y) z = μ x z + μ y z) →
      (∀ x y z, μ x (y + z) = μ x y + μ x z) →
      (∀ x y z, μ (μ x y) z = μ x (μ y z)) →
      (∀ x y, d (x + y) = d x + d y) →
      (∀ x y, σ (x + y) = σ x + σ y) →
      (∀ x, σ (σ x) = x) →
      (∀ x, d (σ x) = -σ (d x)) →
      (∀ x y, σ (μ x y) = μ (σ x) (σ y)) →
      (∀ x y, d (μ x y) = μ (d x) y + μ (σ x) (d y)) →
      (∀ x y, p (x + y) = p x + p y) →
      (∀ x y, h (x + y) = h x + h y) →
      (∀ a, d (i a) = 0) →
      (∀ x, p (d x) = 0) →
      (∀ a, σ (i a) = i (σH a)) →
      (∀ x, d (h x) + h (d x) = x - i (p x)) →
      (∀ a b c : H,
        kadeishviliM2 μ i p (kadeishviliM2 μ i p a b) c =
        kadeishviliM2 μ i p a (kadeishviliM2 μ i p b c)) ∧
      (∀ a b c e : H,
        kadeishviliM2 μ i p (kadeishviliM3 μ σ i p h a b c) e +
        kadeishviliM2 μ i p (σH a) (kadeishviliM3 μ σ i p h b c e) =
        kadeishviliM3 μ σ i p h (kadeishviliM2 μ i p a b) c e -
        kadeishviliM3 μ σ i p h a (kadeishviliM2 μ i p b c) e +
        kadeishviliM3 μ σ i p h a b (kadeishviliM2 μ i p c e)) ∧
      (∀ a b c u v : H,
        p (μ (h (μ (i a) (i b)) + i u) (i c) - μ (σ (i a)) (h (μ (i b) (i c)) + i v)) =
        kadeishviliM3 μ σ i p h a b c +
        kadeishviliM2 μ i p u c - kadeishviliM2 μ i p (σH a) v) := by
  intro A H _ _ μ d σ h σH i p L R ass D S ss ds sm dm P B di pd si ret
  have sub {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (f : X → Y)
      (F : ∀ x y, f (x + y) = f x + f y) (x y : X) : f (x-y) = f x - f y := by
    rw [eq_sub_iff_add_eq, ← F, sub_add_cancel]
  have zero {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (f : X → Y)
      (F : ∀ x y, f (x + y) = f x + f y) : f 0 = 0 := by
    simpa using sub f F 0 0
  have ls (x y z : A) : μ (x-y) z = μ x z - μ y z :=
    sub (fun t => μ t z) (fun u v => L u v z) x y
  have rs (x y z : A) : μ x (y-z) = μ x y - μ x z := sub _ (R x) y z
  have lz (z : A) : μ 0 z = 0 := zero (fun t => μ t z) (fun u v => L u v z)
  have rz (x : A) : μ x 0 = 0 := zero _ (R x)
  have dc (a b : H) : d (μ (i a) (i b)) = 0 := by simp [dm, di, lz, rz]
  have dh (a b : H) : d (h (μ (i a) (i b))) = μ (i a) (i b) - i (p (μ (i a) (i b))) := by
    simpa only [dc, zero h B, add_zero] using ret (μ (i a) (i b))
  have pl (x : A) (a : H) : p (μ (d x) (i a)) = 0 := by
    simpa only [dm, di, rz, add_zero] using pd (μ x (i a))
  have pr (a : H) (x : A) : p (μ (σ (i a)) (d x)) = 0 := by
    simpa only [dm, di, lz, zero_add] using pd (μ (i a) x)
  have ip (x : A) : i (p x) = x - (d (h x) + h (d x)) := by rw [ret, sub_sub_cancel]
  refine ⟨?_, ?_, ?_⟩
  · intro a b c
    unfold kadeishviliM2
    rw [ip (μ (i a) (i b)), ip (μ (i b) (i c))]
    have q := pr (σH a) (h (μ (i b) (i c)))
    rw [← si, ss] at q
    simp only [dc, zero h B, add_zero, ls, rs, sub p P, pl, ass, q]
  · intro a b c e
    have dt (u v w : H) :
        d (μ (h (μ (i u) (i v))) (i w) - μ (σ (i u)) (h (μ (i v) (i w)))) =
        μ (i u) (i (p (μ (i v) (i w)))) - μ (i (p (μ (i u) (i v)))) (i w) := by
      simp only [sub d D, dm, dh, di, ds, zero σ S, neg_zero, rz, lz, ss,
        ls, rs, ass]
      abel
    have bound := pd (μ (σ (h (μ (i a) (i b)))) (h (μ (i c) (i e))))
    have sn (x : A) : μ (-x) (h (μ (i c) (i e))) = -μ x (h (μ (i c) (i e))) := by
      simpa only [zero_sub, lz] using ls 0 x (h (μ (i c) (i e)))
    simp only [dm, ds, dh, ss, sub σ S, sm, sn, ls, rs, ass, P, sub p P,
      show ∀ x, p (-x) = -p x from fun x => by
        simpa only [zero_sub, zero p P] using sub p P 0 x] at bound
    unfold kadeishviliM3 kadeishviliM2
    rw [← si a, ip (_ - _), ip (_ - _)]
    simp only [dt, sub h B, ls, rs, L, R, P, sub p P, pl, pr, ass]
    rw [eq_comm, ← sub_eq_zero, ← bound]
    abel
  · intros
    unfold kadeishviliM3 kadeishviliM2
    simp only [← si, L, R, P, sub p P]
    abel

theorem model :
    ∀ (R : Type) [CommRing R],
      (∀ x y z : Fin 5 → R, nfMul (nfMul x y) z = nfMul x (nfMul y z)) ∧
      (∀ x : Fin 5 → R, nfDiff (nfDiff x) = 0) ∧
      (∀ x y : Fin 5 → R, nfDiff (nfMul x y) = nfMul (nfDiff x) y + nfMul (nfSigma x) (nfDiff y)) ∧
      (∀ u : Fin 3 → R, nfProj (nfIncl u) = u ∧ nfDiff (nfIncl u) = 0 ∧
        nfHomotopy (nfIncl u) = 0 ∧ nfSigma (nfIncl u) = nfIncl (nfSigmaH u)) ∧
      (∀ x : Fin 5 → R, nfProj (nfDiff x) = 0 ∧ nfProj (nfHomotopy x) = 0 ∧
        nfHomotopy (nfHomotopy x) = 0 ∧
        nfDiff (nfHomotopy x) + nfHomotopy (nfDiff x) = x - nfIncl (nfProj x)) ∧
      kadeishviliM2 (nfMul (R := R)) nfIncl nfProj nfAlpha nfAlpha = 0 ∧
      kadeishviliM3 (nfMul (R := R)) nfSigma nfIncl nfProj nfHomotopy nfAlpha nfAlpha nfAlpha =
        nfBeta := by
  intro R _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intros
    repeat' apply And.intro
    all_goals
      funext j
      fin_cases j <;> norm_num [kadeishviliM2, kadeishviliM3, nfMul, nfDiff,
        nfIncl, nfProj, nfSigma, nfSigmaH, nfHomotopy, nfAlpha, nfBeta] <;> first | rfl | (symm; exact sub_self _) | ring

theorem blocks :
    ∀ (A H : Type) [AddCommGroup A] [AddCommGroup H]
      (μ : A → A → A) (d σ h : A → A) (σH : H → H) (i : H → A) (p : A → H),
      (∀ x y z, μ (x + y) z = μ x z + μ y z) →
      (∀ x y z, μ x (y + z) = μ x y + μ x z) →
      (∀ x y z, μ (μ x y) z = μ x (μ y z)) →
      (∀ x y, d (x + y) = d x + d y) →
      (∀ x y, σ (x + y) = σ x + σ y) →
      (∀ x, σ (σ x) = x) →
      (∀ x, d (σ x) = -σ (d x)) →
      (∀ x y, σ (μ x y) = μ (σ x) (σ y)) →
      (∀ x y, d (μ x y) = μ (d x) y + μ (σ x) (d y)) →
      (∀ x y, p (x + y) = p x + p y) →
      (∀ x y, h (x + y) = h x + h y) →
      (∀ a, d (i a) = 0) →
      (∀ x, p (d x) = 0) →
      (∀ a, σ (i a) = i (σH a)) →
      (∀ x, d (h x) + h (d x) = x - i (p x)) →
      (∀ X Y : Fin 2 → Fin 2 → H, ∀ r s : Fin 2,
        kadeishviliM2 (mat2Mul μ) (mat2Map i) (mat2Map p) X Y r s =
          ∑ k : Fin 2, kadeishviliM2 μ i p (X r k) (Y k s)) ∧
      (∀ X Y Z : Fin 2 → Fin 2 → H, ∀ r s : Fin 2,
        kadeishviliM3 (mat2Mul μ) (mat2Map σ) (mat2Map i) (mat2Map p) (mat2Map h) X Y Z r s =
          ∑ k : Fin 2, ∑ l : Fin 2, kadeishviliM3 μ σ i p h (X r k) (Y k l) (Z l s)) ∧
      (∀ X Y Z W : Fin 2 → Fin 2 → H,
        kadeishviliM2 (mat2Mul μ) (mat2Map i) (mat2Map p)
          (kadeishviliM3 (mat2Mul μ) (mat2Map σ) (mat2Map i) (mat2Map p) (mat2Map h) X Y Z) W +
        kadeishviliM2 (mat2Mul μ) (mat2Map i) (mat2Map p)
          (mat2Map σH X)
          (kadeishviliM3 (mat2Mul μ) (mat2Map σ) (mat2Map i) (mat2Map p) (mat2Map h) Y Z W) =
        kadeishviliM3 (mat2Mul μ) (mat2Map σ) (mat2Map i) (mat2Map p) (mat2Map h)
          (kadeishviliM2 (mat2Mul μ) (mat2Map i) (mat2Map p) X Y) Z W -
        kadeishviliM3 (mat2Mul μ) (mat2Map σ) (mat2Map i) (mat2Map p) (mat2Map h)
          X (kadeishviliM2 (mat2Mul μ) (mat2Map i) (mat2Map p) Y Z) W +
        kadeishviliM3 (mat2Mul μ) (mat2Map σ) (mat2Map i) (mat2Map p) (mat2Map h)
          X Y (kadeishviliM2 (mat2Mul μ) (mat2Map i) (mat2Map p) Z W)) := by
  intro A H _ _ μ d σ h σH i p L R ass D S ss ds sm dm P B di pd si ret
  have ps : ∀ x y, p (x - y) = p x - p y := by
    intro x y
    rw [eq_sub_iff_add_eq, ← P, sub_add_cancel]
  refine ⟨?_, ?_, ?_⟩
  · intros
    simp only [kadeishviliM2, mat2Map, mat2Mul, Fin.sum_univ_two, P]
  · intros
    simp only [kadeishviliM3, mat2Map, mat2Mul, Pi.sub_apply, Fin.sum_univ_two,
      B, L, R, ps, P]
    abel
  · apply (transfer _ _ (mat2Mul μ) (mat2Map d) (mat2Map σ) (mat2Map h)
      (mat2Map σH) (mat2Map i) (mat2Map p) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).2.1
    all_goals
      intros
      funext r s
      simp only [mat2Map, mat2Mul, Pi.add_apply, Pi.neg_apply, Pi.zero_apply,
        Pi.sub_apply, Fin.sum_univ_two, L, R, ass, D, S, ss, ds, sm, dm, P, B,
        di, pd, si, ret] <;> abel

end OMA.Aux_mo_357425

theorem OMA.solution : type_of% @OMA.S_mo_357425.main := by
  exact ⟨OMA.Aux_mo_357425.transfer, OMA.Aux_mo_357425.model, OMA.Aux_mo_357425.blocks⟩
