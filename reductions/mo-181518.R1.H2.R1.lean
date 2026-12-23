import OMAReductions.R_mo_181518_R1

open MvPolynomial Finset Function Equiv Matrix

namespace OMA.R_mo_181518_R1_H2_R1

def H1 : Prop :=
  ∀ a b : ℕ, 1 ≤ a → let m := b + 2; let R := MvPolynomial (Fin (m + 1)) ℂ
  let GC := Σ' (O : ℤ → ModuleCat.{0} R) (_ : ∀ p, ℤ → Set (O p)), ∀ p, O p →ₗ[R] O (p + 1)
  let H (n : ℤ) (q : R) := q = 0 ∨ 0 ≤ n ∧ q.IsHomogeneous n.toNat
  let V : GC → Prop := fun ⟨O, g, d⟩ => ∀ p n, (0 : O p) ∈ g p n ∧ ∀ x ∈ g p n,
  (∀ c y, y ∈ g p n → (C c : R) • x + y ∈ g p n) ∧ (∀ k, (X k : R) • x ∈ g p (n + 1)) ∧
  d p x ∈ g (p + 1) n ∧ d (p + 1) (d p x) = 0 ∧ (0 < p → x = 0)
  let Ret (C : GC) (P : ℤ → Prop) := ∀ p, ∃ (ι : ℕ) (t : ℤ), -(m : ℤ) ≤ t ∧ P t ∧
  ∃ (i : C.1 p →ₗ[R] Fin ι → R) (r : (Fin ι → R) →ₗ[R] C.1 p),
  (∀ n x, x ∈ C.2.1 p n → r (i x) = x ∧ ∀ j, H (n + t) (i x j)) ∧ (∀ n y, (∀ j, H (n + t) (y j)) → r y ∈ C.2.1 p n)
  let EQ : GC → GC → Prop := fun ⟨O, g, d⟩ ⟨O', g', d'⟩ => ∃ f : ∀ p, O p →ₗ[R] O' p,
  (∀ p n x, x ∈ g p n → f p x ∈ g' p n ∧ d' p (f p x) = f (p + 1) (d p x)) ∧
  ∀ k p, p ≤ -2 → let z : R := X k
  (∀ s : ℕ, ∀ n x y, z ^ s • d (p + 1) x = 0 → z ^ s • f (p + 1) x = d' p y → x ∈ g (p + 1) n → y ∈ g' p (n + s) →
  ∃ s' : ℕ, ∃ w, z ^ s' • x = d p w ∧ w ∈ g p (n + s')) ∧
  (∀ s : ℕ, ∀ n y, z ^ s • d' (p + 1) y = 0 → y ∈ g' (p + 1) n →
  ∃ s' : ℕ, ∃ x w, z ^ s' • d (p + 1) x = 0 ∧ z ^ s' • y = f (p + 1) x + d' p w ∧ x ∈ g (p + 1) (n + s') ∧ w ∈ g' p (n + s'))
  ∀ W0 W Z S Sh : GC,
  (∀ p n x, x ∈ W0.2.1 p n → W0.2.2 p x ∈ W0.2.1 (p + 1) n ∧ W0.2.2 (p + 1) (W0.2.2 p x) = 0 ∧ (-1 < p → x = 0)) →
  V W → V Z → V S →
  (∀ p n x, x ∈ Sh.2.1 p n → Sh.2.2 p x ∈ Sh.2.1 (p + 1) n ∧ Sh.2.2 (p + 1) (Sh.2.2 p x) = 0 ∧ (1 < p → x = 0)) →
  Ret W0 (· < 0) → EQ W0 ⟨W.1, fun p n => W.2.1 p (n + a), W.2.2⟩ → EQ W Z → EQ S Z →
  EQ Sh ⟨S.1, fun p n => S.2.1 p (n + a), S.2.2⟩ → Ret Sh (fun _ => True) → (∀ p < 0, ∀ x ∈ Sh.2.1 p 0, x = 0) →
  (∀ k p, p = -1 ∨ p = 0 → ∀ s : ℕ, ∀ n x, (X k : R) ^ s • Sh.2.2 (p + 1) x = 0 → x ∈ Sh.2.1 (p + 1) n →
  ∃ s' : ℕ, ∃ w, (X k : R) ^ s' • x = Sh.2.2 p w ∧ w ∈ Sh.2.1 p (n + s')) →
  ∀ x ∈ Sh.2.1 0 0, Sh.2.2 0 x = 0 → x = 0

def H2 : Prop :=
  ∀ a b : ℕ, 1 ≤ a → let m := b + 2; let K := m * a; let R := MvPolynomial (Fin (m + 1)) ℂ
  let H (n : ℤ) (q : R) := q = 0 ∨ 0 ≤ n ∧ q.IsHomogeneous n.toNat
  let I := Fin (b + 1) → Fin (K + b + 1) ⊕ Fin (K + 1)
  let gS p n : Set (I → R) := if -(b + 1 : ℤ) ≤ p ∧ p ≤ 0 then {u | (∀ f, #{t | (f t).isLeft} ≠ (-p).toNat → u f = 0) ∧ (∀ f, H (n + a + p) (u f)) ∧ ∀ f (s : Fin b), u (f ∘ swap s.castSucc s.succ) = if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -u f else u f} else {0}
  let dS : (I → R) →ₗ[R] I → R := mulVecLin fun f f' => ∑ t, match f t, f' t with | .inr v, .inl e => let q := e.1 + 1 - v.1; if h : f' = update f t (.inl e) ∧ v.1 ≤ e.1 + 1 ∧ q ≤ m then (-1 : R) ^ #{s | s < t ∧ (f s).isLeft} * (((m * v.1 : R) - K * q) * (X ⟨q, by omega⟩ : R)) else 0 | _, _ => 0
  ∃ (O : ℤ → ModuleCat.{0} R) (g : ∀ p, ℤ → Set (O p)) (d : ∀ p, O p →ₗ[R] O (p + 1)) (f : ∀ p, O p →ₗ[R] I → R),
  (∀ p n x, x ∈ g p n → d p x ∈ g (p + 1) n ∧ d (p + 1) (d p x) = 0 ∧ (1 < p → x = 0) ∧ f p x ∈ gS p n ∧ dS (f p x) = f (p + 1) (d p x)) ∧
  (∀ k, let z : R := X k; (∀ p ≤ -2, (∀ s : ℕ, ∀ n x y, z ^ s • d (p + 1) x = 0 → z ^ s • f (p + 1) x = dS y → x ∈ g (p + 1) n → y ∈ gS p (n + s) → ∃ s' : ℕ, ∃ w, z ^ s' • x = d p w ∧ w ∈ g p (n + s')) ∧ (∀ s : ℕ, ∀ n y, z ^ s • dS y = 0 → y ∈ gS (p + 1) n → ∃ s' : ℕ, ∃ x w, z ^ s' • d (p + 1) x = 0 ∧ z ^ s' • y = f (p + 1) x + dS w ∧ x ∈ g (p + 1) (n + s') ∧ w ∈ gS p (n + s'))) ∧ ∀ p, p = -1 ∨ p = 0 → ∀ s : ℕ, ∀ n x, z ^ s • d (p + 1) x = 0 → x ∈ g (p + 1) n → ∃ s' : ℕ, ∃ w, z ^ s' • x = d p w ∧ w ∈ g p (n + s')) ∧
  (∀ p, ∃ (ι : ℕ) (t : ℤ), -(m : ℤ) ≤ t ∧ ∃ (i : O p →ₗ[R] Fin ι → R) (r : (Fin ι → R) →ₗ[R] O p), (∀ n x, x ∈ g p n → r (i x) = x ∧ ∀ j, H (n + t) (i x j)) ∧ (∀ n y, (∀ j, H (n + t) (y j)) → r y ∈ g p n)) ∧
  (∀ p < 0, ∀ x ∈ g p 0, x = 0) ∧ ((∀ x ∈ g 0 0, d 0 x = 0 → x = 0) → ∀ P : MvPolynomial (Fin (K + 1)) ℂ, P.IsHomogeneous m → aeval (fun i => ((∑ j, Polynomial.C (X j : R) * Polynomial.X ^ j.1) ^ a).coeff i.1) P = 0 → P = 0)

def H3 : Prop :=
  ∀ a b : ℕ, 1 ≤ a → let m := b + 2; let K := m * a; let R := MvPolynomial (Fin (m + 1)) ℂ
  let H (n : ℤ) (q : R) := q = 0 ∨ 0 ≤ n ∧ q.IsHomogeneous n.toNat
  let I := Fin (b + 1) → Fin (K + b + 1) ⊕ Fin (K + 1)
  let gW p n : Set (I → R) := if -(b + 1 : ℤ) ≤ p ∧ p ≤ 0 then {u |
  (∀ f, #{t | (f t).isLeft} ≠ b + 1 - (-p).toNat → u f = 0) ∧ (∀ f, H (n + p) (u f)) ∧
  ∀ f (s : Fin b), u (f ∘ swap s.castSucc s.succ) = if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -u f else u f} else {0}
  let dW : (I → R) →ₗ[R] I → R := mulVecLin (transpose fun f f' => ∑ t, match f t, f' t with
  | .inr v, .inl e => let q := e.1 + 1 - v.1; if h : f' = update f t (.inl e) ∧ v.1 ≤ e.1 + 1 ∧ q ≤ m then
  (-1 : R) ^ #{s | s < t ∧ (f s).isLeft} * (((m * v.1 : R) - K * q) * (X ⟨q, by omega⟩ : R)) else 0 | _, _ => 0)
  (∀ p n, (0 : I → R) ∈ gW p n ∧ ∀ x ∈ gW p n, (∀ c y, y ∈ gW p n → (C c : R) • x + y ∈ gW p n) ∧
  (∀ k, (X k : R) • x ∈ gW p (n + 1)) ∧ dW x ∈ gW (p + 1) n ∧ dW (dW x) = 0 ∧ (0 < p → x = 0)) ∧
  ∃ (O : ℤ → ModuleCat.{0} R) (g : ∀ p, ℤ → Set (O p)) (d : ∀ p, O p →ₗ[R] O (p + 1)),
  (∀ p n x, x ∈ g p n → d p x ∈ g (p + 1) n ∧ d (p + 1) (d p x) = 0 ∧ (-1 < p → x = 0)) ∧
  (∀ p, ∃ (ι : ℕ) (t : ℤ), -(m : ℤ) ≤ t ∧ t < 0 ∧ ∃ (i : O p →ₗ[R] Fin ι → R) (r : (Fin ι → R) →ₗ[R] O p),
  (∀ n x, x ∈ g p n → r (i x) = x ∧ ∀ j, H (n + t) (i x j)) ∧ (∀ n y, (∀ j, H (n + t) (y j)) → r y ∈ g p n)) ∧
  ∃ f : ∀ p, O p →ₗ[R] I → R, (∀ p n x, x ∈ g p n → f p x ∈ gW p (n + a) ∧ dW (f p x) = f (p + 1) (d p x)) ∧
  ∀ k p, p ≤ -2 → let z : R := X k
  (∀ s : ℕ, ∀ n x y, z ^ s • d (p + 1) x = 0 → z ^ s • f (p + 1) x = dW y → x ∈ g (p + 1) n → y ∈ gW p (n + s + a) →
  ∃ s' : ℕ, ∃ w, z ^ s' • x = d p w ∧ w ∈ g p (n + s')) ∧
  (∀ s : ℕ, ∀ n y, z ^ s • dW y = 0 → y ∈ gW (p + 1) (n + a) →
  ∃ s' : ℕ, ∃ x w, z ^ s' • d (p + 1) x = 0 ∧ z ^ s' • y = f (p + 1) x + dW w ∧ x ∈ g (p + 1) (n + s') ∧ w ∈ gW p (n + s' + a))

def H4 : Prop :=
  ∀ a b : ℕ, 1 ≤ a → let m := b + 2; let K := m * a; let R := MvPolynomial (Fin (m + 1)) ℂ
  let H (n : ℤ) (q : R) := q = 0 ∨ 0 ≤ n ∧ q.IsHomogeneous n.toNat
  let I := Fin (b + 1) → Fin (K + b + 1) ⊕ Fin (K + 1)
  let Sym l p n : Set (I → R) := if -(b + 1 : ℤ) ≤ p ∧ p ≤ 0 then {u |
  (∀ f, #{t | (f t).isLeft} ≠ l → u f = 0) ∧ (∀ f, H (n + p) (u f)) ∧
  ∀ f (s : Fin b), u (f ∘ swap s.castSucc s.succ) = if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -u f else u f} else {0}
  let gS p n := Sym (-p).toNat p n; let gW p n := Sym (b + 1 - (-p).toNat) p n
  let M : Matrix I I R := fun f f' => ∑ t, match f t, f' t with
  | .inr v, .inl e => let q := e.1 + 1 - v.1; if h : f' = update f t (.inl e) ∧ v.1 ≤ e.1 + 1 ∧ q ≤ m then
  (-1 : R) ^ #{s | s < t ∧ (f s).isLeft} * (((m * v.1 : R) - K * q) * (X ⟨q, by omega⟩ : R)) else 0 | _, _ => 0
  let dS : (I → R) →ₗ[R] I → R := mulVecLin M; let dW : (I → R) →ₗ[R] I → R := mulVecLin Mᵀ
  let V (O : ℤ → ModuleCat.{0} R) (g : ∀ p, ℤ → Set (O p)) (d : ∀ p, O p →ₗ[R] O (p + 1)) :=
  ∀ p n, (0 : O p) ∈ g p n ∧ ∀ x ∈ g p n, (∀ c y, y ∈ g p n → (C c : R) • x + y ∈ g p n) ∧
  (∀ k, (X k : R) • x ∈ g p (n + 1)) ∧ d p x ∈ g (p + 1) n ∧ d (p + 1) (d p x) = 0 ∧ (0 < p → x = 0)
  V (fun _ => ModuleCat.of R (I → R)) gS (fun _ => dS) ∧
  ∃ (O : ℤ → ModuleCat.{0} R) (g : ∀ p, ℤ → Set (O p)) (d : ∀ p, O p →ₗ[R] O (p + 1)), V O g d ∧
  let EQ (g0 : ℤ → ℤ → Set (I → R)) (d0 : (I → R) →ₗ[R] I → R) := ∃ f : ∀ p, (I → R) →ₗ[R] O p,
  (∀ p n x, x ∈ g0 p n → f p x ∈ g p n ∧ d p (f p x) = f (p + 1) (d0 x)) ∧
  ∀ k p, p ≤ -2 → let z : R := X k
  (∀ s : ℕ, ∀ n x y, z ^ s • d0 x = 0 → z ^ s • f (p + 1) x = d p y → x ∈ g0 (p + 1) n → y ∈ g p (n + s) →
  ∃ s' : ℕ, ∃ w, z ^ s' • x = d0 w ∧ w ∈ g0 p (n + s')) ∧
  (∀ s : ℕ, ∀ n y, z ^ s • d (p + 1) y = 0 → y ∈ g (p + 1) n →
  ∃ s' : ℕ, ∃ x w, z ^ s' • d0 x = 0 ∧ z ^ s' • y = f (p + 1) x + d p w ∧ x ∈ g0 (p + 1) (n + s') ∧ w ∈ g p (n + s'))
  EQ gW dW ∧ EQ gS dS

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_181518_R1.H2 := by
  intro h1 h2 h3 h4 a b ha hb
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb
  let m := b' + 2; let K := m * a; let R := MvPolynomial (Fin (m + 1)) ℂ
  let H (n : ℤ) (q : R) := q = 0 ∨ 0 ≤ n ∧ q.IsHomogeneous n.toNat
  let I := Fin (b' + 1) → Fin (K + b' + 1) ⊕ Fin (K + 1)
  let Sym l p n : Set (I → R) := if -(b' + 1 : ℤ) ≤ p ∧ p ≤ 0 then {u |
    (∀ f, #{t | (f t).isLeft} ≠ l → u f = 0) ∧ (∀ f, H (n + p) (u f)) ∧
    ∀ f (s : Fin b'), u (f ∘ swap s.castSucc s.succ) = if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -u f else u f} else {0}
  let M : Matrix I I R := fun f f' => ∑ t, match f t, f' t with
    | .inr v, .inl e => let q := e.1 + 1 - v.1; if h : f' = update f t (.inl e) ∧ v.1 ≤ e.1 + 1 ∧ q ≤ m then
      (-1 : R) ^ #{s | s < t ∧ (f s).isLeft} * (((m * v.1 : R) - K * q) * (X ⟨q, by omega⟩ : R)) else 0 | _, _ => 0
  let S : Σ' (O : ℤ → ModuleCat.{0} R) (_ : ∀ p, ℤ → Set (O p)), ∀ p, O p →ₗ[R] O (p + 1) :=
    ⟨fun _ => ModuleCat.of R (I → R), fun p n => Sym (-p).toNat p n, fun _ => mulVecLin M⟩
  let W : Σ' (O : ℤ → ModuleCat.{0} R) (_ : ∀ p, ℤ → Set (O p)), ∀ p, O p →ₗ[R] O (p + 1) :=
    ⟨fun _ => ModuleCat.of R (I → R), fun p n => Sym (b' + 1 - (-p).toNat) p n, fun _ => mulVecLin Mᵀ⟩
  obtain ⟨OS, gS, dS, fS, hShAll, hShK, hShR, hShN, hPsi⟩ := h2 a b' ha
  obtain ⟨hWV, OW, gW, dW, hW0V, hW0R, hW0E⟩ := h3 a b' ha
  obtain ⟨hSV, OZ, gZ, dZ, hZV, hWZ, hSZ⟩ := h4 a b' ha
  have hShV : ∀ p n x, x ∈ gS p n → dS p x ∈ gS (p + 1) n ∧ dS (p + 1) (dS p x) = 0 ∧ (1 < p → x = 0) :=
    fun p n x hx => let h := hShAll p n x hx; ⟨h.1, h.2.1, h.2.2.1⟩
  have hShE : ∃ f : ∀ p, OS p →ₗ[R] I → R, (∀ p n x, x ∈ gS p n → f p x ∈ S.2.1 p (n + a) ∧ S.2.2 p (f p x) = f (p + 1) (dS p x)) ∧
      ∀ k p, p ≤ -2 → let z : R := X k
      (∀ s : ℕ, ∀ n x y, z ^ s • dS (p + 1) x = 0 → z ^ s • f (p + 1) x = S.2.2 p y → x ∈ gS (p + 1) n → y ∈ S.2.1 p ((n + s) + a) →
        ∃ s' : ℕ, ∃ w, z ^ s' • x = dS p w ∧ w ∈ gS p (n + s')) ∧
      (∀ s : ℕ, ∀ n y, z ^ s • S.2.2 (p + 1) y = 0 → y ∈ S.2.1 (p + 1) (n + a) →
        ∃ s' : ℕ, ∃ x w, z ^ s' • dS (p + 1) x = 0 ∧ z ^ s' • y = f (p + 1) x + S.2.2 p w ∧ x ∈ gS (p + 1) (n + s') ∧ w ∈ S.2.1 p ((n + s') + a)) :=
    ⟨fS, fun p n x hx => let h := hShAll p n x hx; ⟨h.2.2.2.1, h.2.2.2.2⟩, fun k p hp => (hShK k).1 p hp⟩
  have hShEx : ∀ k p, p = -1 ∨ p = 0 → ∀ s : ℕ, ∀ n x, (X k : R) ^ s • dS (p + 1) x = 0 → x ∈ gS (p + 1) n →
      ∃ s' : ℕ, ∃ w, (X k : R) ^ s' • x = dS p w ∧ w ∈ gS p (n + s') :=
    fun k p hp => (hShK k).2 p hp
  have hShR' : ∀ p, ∃ (ι : ℕ) (t : ℤ), -(m : ℤ) ≤ t ∧ True ∧
      ∃ (i : OS p →ₗ[R] Fin ι → R) (r : (Fin ι → R) →ₗ[R] OS p),
        (∀ n x, x ∈ gS p n → r (i x) = x ∧ ∀ j, H (n + t) (i x j)) ∧ (∀ n y, (∀ j, H (n + t) (y j)) → r y ∈ gS p n) := by
    intro p; obtain ⟨ι, t, ht, rest⟩ := hShR p; exact ⟨ι, t, ht, trivial, rest⟩
  exact hPsi (h1 a b' ha ⟨OW, gW, dW⟩ W ⟨OZ, gZ, dZ⟩ S ⟨OS, gS, dS⟩ hW0V hWV hZV hSV hShV hW0R hW0E hWZ hSZ hShE hShR' hShN hShEx)

end OMA.R_mo_181518_R1_H2_R1
