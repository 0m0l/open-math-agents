import OMAStatements.S_mo_48604
import Mathlib

open OMA.S_mo_48604

namespace OMA.P_mo_48604

lemma sum_zero {A : Type} (R : RingData A) (h : IsRing R) (n : Nat)
    (f : (k : Nat) → k < n → A) (hf : ∀ k hk, f k hk = R.zero) :
    finSum R n f = R.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finSum, ih _ (fun k hk => hf k _), hf, h.1]

lemma add_trunc {A : Type} (R : RingData A) (m : Nat) (f g : Nat → A) :
    trunc R m (fpsAdd R f g) = trunc R m (fpsAdd R (trunc R m f) (trunc R m g)) := by
  funext n
  by_cases hn : n < m <;> simp [trunc, fpsAdd, hn]

lemma mul_trunc {A : Type} (R : RingData A) (m : Nat) (f g : Nat → A) :
    trunc R m (fpsMul R f g) = trunc R m (fpsMul R (trunc R m f) (trunc R m g)) := by
  funext n
  by_cases hn : n < m
  · simp only [trunc, hn, if_true, fpsMul]
    congr 1
    funext k hk
    have hkm : k < m := by omega
    have hnm : n - k < m := by omega
    simp [trunc, hkm, hnm]
  · simp [trunc, hn]

lemma coeff {A B : Type} (R : RingData A) (phi : Nat → B → Nat → A)
    (hc : ∀ m b, trunc R m (phi (m+1) b) = phi m b)
    (b : B) (n m : Nat) (hm : n < m) :
    phi m b n = phi (n+1) b n := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : n < m
    · have he := congrFun (hc m b) n
      simp [trunc, h] at he
      exact he.trans (ih h)
    · have he : m = n := by omega
      subst m
      rfl

lemma int_coeff_zero (p : Nat → Int) :
    fpsMul intRing p oneMinusT 0 = p 0 := by
  simp [fpsMul, finSum, intRing, oneMinusT]

lemma int_coeff_succ (p : Nat → Int) (n : Nat) :
    fpsMul intRing p oneMinusT (n+1) = p (n+1) - p n := by
  have h : IsRing intRing := by
    simp [IsRing, intRing]
  unfold fpsMul
  rw [finSum, finSum]
  have hz : finSum intRing n (fun k _ => intRing.mul (p k) (oneMinusT (n+1-k))) = 0 := by
    apply sum_zero intRing h
    intro k hk
    have h0 : n+1-k ≠ 0 := by omega
    have h1 : n+1-k ≠ 1 := by omega
    simp [oneMinusT, h0, h1, intRing]
  rw [hz]
  have hsub : n+1-n = 1 := by omega
  simp [intRing, oneMinusT, hsub]
  ring

end OMA.P_mo_48604

open OMA.P_mo_48604

theorem OMA.solution : type_of% @OMA.S_mo_48604.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B RA RB hR
    refine ⟨fun m f g => ⟨add_trunc RA m f g, mul_trunc RA m f g⟩, ?_⟩
    intro phi hs hc ho ha hm
    let Phi : B → Nat → A := fun b n => phi (n+1) b n
    have ht : ∀ m b, trunc RA m (Phi b) = phi m b := by
      intro m b
      funext n
      by_cases hn : n < m
      · simpa [trunc, hn, Phi] using (coeff RA phi hc b n m hn).symm
      · have he := congrFun (hs m b) n
        simpa [trunc, hn] using he
    have inj : ∀ f g : Nat → A, (∀ m, trunc RA m f = trunc RA m g) → f = g := by
      intro f g h
      funext n
      have he := congrFun (h (n+1)) n
      simpa [trunc] using he
    refine ⟨Phi, ⟨?_, ?_, ?_, ht⟩, ?_⟩
    · apply inj
      intro m
      rw [ht, ho]
    · intro x y
      apply inj
      intro m
      rw [ht, ha, add_trunc RA m (Phi x) (Phi y), ht, ht]
    · intro x y
      apply inj
      intro m
      rw [ht, hm, mul_trunc RA m (Phi x) (Phi y), ht, ht]
    · intro Psi hp
      funext b
      apply inj
      intro m
      rw [hp, ht]
  · intro A RA hR
    refine ⟨?_, ?_⟩
    · intro f hf
      funext n
      cases n with
      | zero => simp [fpsMul, finSum, fpsInvUnit, fpsOne, hf, hR.1, hR.2.2.2.1]
      | succ n =>
        simp only [fpsMul, finSum, Nat.sub_self, hf, hR.2.2.2.1, fpsInvUnit, fpsOne,
          Nat.succ_ne_zero, if_false, hR.2.2.1]
    · have hp : ∀ m n, n < m → fpsPow RA (fpsT RA) m n = RA.zero := by
        intro m
        induction m with
        | zero => intro n hn; omega
        | succ m ih =>
          intro n hn
          unfold fpsPow fpsMul
          apply sum_zero RA hR
          intro k hk
          by_cases h : n-k = 1
          · have hk' : k < m := by omega
            simp [fpsT, h, ih k hk', hR.2.2.2.1]
          · simp [fpsT, h, hR.2.2.2.2.2]
      intro m
      funext n
      by_cases hn : n < m
      · simp [trunc, hn, hp m n hn]
      · simp [trunc, hn]
  · constructor
    · funext n
      cases n with
      | zero => rw [int_coeff_zero]; simp [geomSeries, fpsOne, intRing]
      | succ n => rw [int_coeff_succ]; simp [geomSeries, fpsOne, intRing]
    · intro p ⟨d, hd⟩ he
      have hp : ∀ n, p n = 1 := by
        intro n
        induction n with
        | zero =>
          have hh := congrFun he 0
          change fpsMul intRing p oneMinusT 0 = fpsOne intRing 0 at hh
          rw [int_coeff_zero] at hh
          simpa [fpsOne, intRing] using hh
        | succ n ih =>
          have hh := congrFun he (n+1)
          change fpsMul intRing p oneMinusT (n+1) = fpsOne intRing (n+1) at hh
          rw [int_coeff_succ] at hh
          simp [fpsOne, intRing] at hh
          omega
      have hd' := hd d (Nat.le_refl d)
      have hp' := hp d
      omega
