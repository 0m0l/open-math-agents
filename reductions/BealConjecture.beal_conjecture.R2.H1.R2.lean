import OMAReductions.R_BealConjecture_beal_conjecture_R2
import Mathlib

/-! Necessary conditions for the Beal branch in which none of the three
bases is a positive power of two. The remaining cases satisfy all three
tests on the original powers. -/
namespace OMA.R_BealConjecture_beal_conjecture_R2_H1_R2

def H1 : Prop := ∀ U V C n : ℕ, 0<U → 0<V → U.Coprime V → U^3+V^3=C^n → 3≤n → ¬3∣U+V →
    let P := U^2+2*U*V+4*V^2
    let Q := 4*U^2+2*U*V+V^2
    let S := fun M:ℕ => M.primeFactors.filter (fun q => 7<q ∧ q%6=1)
    let B := fun M:ℕ => (S M).lcm (fun q => (q-1)/6)
    (∃ d:ℕ, 1<d ∧ d.Coprime 6 ∧ (n=d ∨ n=2*d) ∧ d∣(B P).gcd (B Q) ∧
     n∣2*(B P).gcd (B Q) ∧ 6^(S P).card*d < (∏q∈S P,q) ∧ 6^(S Q).card*d < (∏q∈S Q,q)) ∧
    ∀ p k:ℕ, p.Prime → 5≤p → let m := p^(k+1)
    m∣n → k+2≤P.primeFactors.card ∧ k+2≤Q.primeFactors.card ∧ 6*m < min P Q ∧
    ∃ q s:ℕ, q.Prime ∧ s.Prime ∧ q≠s ∧ q∣P ∧ s∣Q ∧
      ¬q∣C ∧ ¬s∣C ∧ 6*m∣q-1 ∧ 6*m∣s-1 ∧ ∀ (_hq:Fact q.Prime) (_hs:Fact s.Prime),
      (∃ (w:ℤ_[q]) (v:ℤ_[s]), orderOf w=m ∧ orderOf v=m) ∧
      ∀ (x:ℤ_[q]) (y:ℤ_[s]), x^n=((C^n:ℕ):ℤ_[q]) → y^n=((C^n:ℕ):ℤ_[s]) →
      ((x=(C:ℤ_[q]) ∧ y=(C:ℤ_[s])) ↔
       (PadicInt.toZModPow 1 x=(C:ZMod (q^1)) ∧ PadicInt.toZModPow 1 y=(C:ZMod (s^1))))

def H2 : Prop := ∀ A B C:ℕ, 0<A → 0<B → 0<C → A.Coprime C → A^3+B^5=C^11 →
    let contact := fun (X Y h t:ℕ) =>
      let K := fun q:ℕ => h*X.factorization q-(11:ℕ).factorization q
      (∀ q∈X.primeFactors, ∀ _hq:Fact q.Prime,
         (∃! z:ℤ_[q], z^11=(Y:ℤ_[q])^t ∧ ∀ k:ℕ,
          (PadicInt.toZModPow k z=(C:ZMod (q^k)) ↔ k≤K q)) ∧
         (∃! w:ℤ_[q], w^11=(Y:ℤ_[q]) ∧ w^t≠(C:ℤ_[q]) ∧
          (w^t-(C:ℤ_[q])).valuation+(11:ℕ).factorization q=h*X.factorization q)) ∧
      (¬∃ D:ℕ, 0<D ∧ D^11=Y^t ∧ ∀ q∈X.primeFactors, D ≡ C [MOD q^(K q)]) ∧
      (∀ D:ℕ, 0<D → D^11=Y^t → ∃ q∈X.primeFactors, 22∣q-1 ∧ ¬D ≡ C [MOD q])
    contact A B 3 5 ∧ contact B A 5 3

def H3 : Prop := ∀ p q m n C r e : ℕ, p.Prime → q.Prime → r.Prime → Odd r → 0 < m → 0 < n →
    (¬∃ x:ZMod p, x^r=(q:ZMod p)) → (¬∃ x:ZMod q, x^r=(p:ZMod q)) → r∣e → p^m+q^n≠C^e

def H4 : Prop := ∀ a b c i j r:ℕ, 0<a → 0<b → 0<c → 2 < i → 2 < j → 2 < r →
    (¬∃ k:ℕ, 0<k ∧ a=2^k) → (¬∃ k:ℕ, 0<k ∧ b=2^k) → (¬∃ k:ℕ, 0<k ∧ c=2^k) →
    a^i+b^j=c^r →
    (∀ U V:ℕ, a^i=U^3 → b^j=V^3 → U.Coprime V → ¬3∣U+V →
     let P := U^2+2*U*V+4*V^2
    let Q := 4*U^2+2*U*V+V^2
    let S := fun M:ℕ => M.primeFactors.filter (fun q => 7<q ∧ q%6=1)
    let B := fun M:ℕ => (S M).lcm (fun q => (q-1)/6)
    (∃ d:ℕ, 1<d ∧ d.Coprime 6 ∧ (r=d ∨ r=2*d) ∧ d∣(B P).gcd (B Q) ∧
     r∣2*(B P).gcd (B Q) ∧ 6^(S P).card*d < (∏q∈S P,q) ∧ 6^(S Q).card*d < (∏q∈S Q,q)) ∧
    ∀ p k:ℕ, p.Prime → 5≤p → let m := p^(k+1)
    m∣r → k+2≤P.primeFactors.card ∧ k+2≤Q.primeFactors.card ∧ 6*m < min P Q ∧
    ∃ q s:ℕ, q.Prime ∧ s.Prime ∧ q≠s ∧ q∣P ∧ s∣Q ∧
      ¬q∣c ∧ ¬s∣c ∧ 6*m∣q-1 ∧ 6*m∣s-1 ∧ ∀ (_hq:Fact q.Prime) (_hs:Fact s.Prime),
      (∃ (w:ℤ_[q]) (v:ℤ_[s]), orderOf w=m ∧ orderOf v=m) ∧
      ∀ (x:ℤ_[q]) (y:ℤ_[s]), x^r=((c^r:ℕ):ℤ_[q]) → y^r=((c^r:ℕ):ℤ_[s]) →
      ((x=(c:ℤ_[q]) ∧ y=(c:ℤ_[s])) ↔
       (PadicInt.toZModPow 1 x=(c:ZMod (q^1)) ∧ PadicInt.toZModPow 1 y=(c:ZMod (s^1))))) →
    (∀ A B:ℕ, a^i=A^3 → b^j=B^5 → r=11 → A.Coprime c → let contact := fun (X Y h t:ℕ) =>
      let K := fun q:ℕ => h*X.factorization q-(11:ℕ).factorization q
      (∀ q∈X.primeFactors, ∀ _hq:Fact q.Prime,
         (∃! z:ℤ_[q], z^11=(Y:ℤ_[q])^t ∧ ∀ k:ℕ,
          (PadicInt.toZModPow k z=(c:ZMod (q^k)) ↔ k≤K q)) ∧
         (∃! w:ℤ_[q], w^11=(Y:ℤ_[q]) ∧ w^t≠(c:ℤ_[q]) ∧
          (w^t-(c:ℤ_[q])).valuation+(11:ℕ).factorization q=h*X.factorization q)) ∧
      (¬∃ D:ℕ, 0<D ∧ D^11=Y^t ∧ ∀ q∈X.primeFactors, D ≡ c [MOD q^(K q)]) ∧
      (∀ D:ℕ, 0<D → D^11=Y^t → ∃ q∈X.primeFactors, 22∣q-1 ∧ ¬D ≡ c [MOD q])
    contact A B 3 5 ∧ contact B A 5 3) →
    (∀ p q m n e:ℕ, p.Prime → q.Prime → 0 < m → 0 < n → a^i=p^m → b^j=q^n → e.Prime → Odd e → e∣r →
      (∃ x:ZMod p, x^e=(q:ZMod p)) ∨ (∃ x:ZMod q, x^e=(p:ZMod q))) →
    1<a.gcd (b.gcd c)

theorem original_base_pos {a i U k:ℕ} (ap : 0<a) (kp : k≠0) (cube : a^i=U^k) : 0<U := by
  have pos := Nat.pow_pos ap (n:=i)
  rw [cube] at pos
  by_contra! h
  simp [Nat.le_zero.mp h,kp] at pos

theorem main : H1 → H2 → H3 → H4 → OMA.R_BealConjecture_beal_conjecture_R2.H1 := by
  classical
  intro chords contacts residues remaining
  intro a b c i j r az bz cz ig jg rg an bn cn eq
  have ap := Nat.pos_of_ne_zero az
  have bp := Nat.pos_of_ne_zero bz
  have cp := Nat.pos_of_ne_zero cz
  refine remaining a b c i j r ap bp cp ig jg rg an bn cn eq ?_ ?_ ?_
  · intro U V au bv co nr
    have uv : U^3+V^3=c^r := by simpa only [au,bv] using eq
    exact chords U V c r (original_base_pos ap (by decide) au)
      (original_base_pos bp (by decide) bv) co uv rg nr
  · rintro X Y ax by' rfl xc
    have xy : X^3+Y^5=c^11 := by simpa only [ax,by'] using eq
    exact contacts X Y c (original_base_pos ap (by decide) ax)
      (original_base_pos bp (by decide) by') cp xc xy
  · intro p q m n e pp qq mp np am bn' ep eo er
    by_contra miss
    push Not at miss
    exact residues p q m n c e r pp qq ep eo mp np (not_exists.mpr miss.1) (not_exists.mpr miss.2)
      er (by simpa only [am,bn'] using eq)

end OMA.R_BealConjecture_beal_conjecture_R2_H1_R2
