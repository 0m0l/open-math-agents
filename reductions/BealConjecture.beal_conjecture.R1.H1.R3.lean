import OMAReductions.R_BealConjecture_beal_conjecture_R1
import Mathlib

/-! When the output has an eleventh root, two residue-character
conditions exclude whole families of bases and factored summands. -/
namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R3

def H1 : Prop := ∀ A B i j C r:ℕ, 0 < j → 11∣r →
    ((A≡899 [MOD 4577] ∧ B≡598 [MOD 4577]) ∨
     ((A≡39 [MOD 1541] ∧ B≡6901 [MOD 1541]) ∨
       ((B:ZMod 67)=0 ∧ (B:ZMod 23)=1 ∧ (A:ZMod 67)^6≠0 ∧ (A:ZMod 67)^6≠1 ∧ (A:ZMod 23)^11=1)) ∨
     (∃ s t:ℕ, s.Prime ∧ (B:ZMod s)=0 ∧ (¬∃ u:ZMod s, u^11=(A:ZMod s)) ∧
       (A:ZMod t)^11=1 ∧ (B:ZMod t)=1 ∧ ¬∃ u:ZMod t, u^11=2) ∨
     ∃ a b c d:ℕ, 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧
       A^i=331^a*353^b ∧ B^j=397^c*463^d) → A^i+B^j≠C^r

def H2 : Prop := ∀ P Q R x y z:ℕ, P≠0 → Q≠0 → R≠0 →
    (2 < x ∧ x.Prime) → (2 < y ∧ y.Prime) → (2 < z ∧ z.Prime) → P^x+Q^y=R^z →
    (let excluded := fun (A B i j:ℕ) => (A≡899 [MOD 4577] ∧ B≡598 [MOD 4577]) ∨
     ((A≡39 [MOD 1541] ∧ B≡6901 [MOD 1541]) ∨
       ((B:ZMod 67)=0 ∧ (B:ZMod 23)=1 ∧ (A:ZMod 67)^6≠0 ∧ (A:ZMod 67)^6≠1 ∧ (A:ZMod 23)^11=1)) ∨
     (∃ s t:ℕ, s.Prime ∧ (B:ZMod s)=0 ∧ (¬∃ u:ZMod s, u^11=(A:ZMod s)) ∧
       (A:ZMod t)^11=1 ∧ (B:ZMod t)=1 ∧ ¬∃ u:ZMod t, u^11=2) ∨
     ∃ a b c d:ℕ, 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧
       A^i=331^a*353^b ∧ B^j=397^c*463^d
     (11∣z ∨ ∃ T:ℕ, R=T^11) → ¬excluded P Q x y ∧ ¬excluded Q P y x) →
    (∀ r : ℕ, r.Prime → 3 ≤ r → (P^x).Coprime (Q^y) →
     (r ∣ z ∨ ∃ D : ℕ, R = D^r) →
     let cert := fun (strict : Bool) (T O : ℕ) => ∃ n m : ℕ, ∃ (b e : Fin n → ℕ) (q h : Fin m → ℕ)
        (g : (j : Fin m) → (ZMod (q j))ˣ) (a : Fin m → Fin n → ℕ),
        T = ∏ i, b i ^ e i ∧ (∀ j, (q j).Prime) ∧ (∀ j, r * h j = q j - 1) ∧
        (∀ j, orderOf (g j) = r) ∧
        (∀ j i, (b i : ZMod (q j)) ^ h j = (g j : ZMod (q j)) ^ a j i) ∧
        Function.Injective (Matrix.mulVec (fun j i => (a j i : ZMod r))) ∧
        (strict=true → (∀ i, (b i).Prime) ∧ ∀ j, q j ∣ O) ∧
        ∀ j, q j ∣ O ∨ ∃ u : ZMod (q j), u ^ r = (T : ZMod (q j))
     let hit := fun (d : ℕ) => d ∣ P^x ∨ d ∣ Q^y ∨ d ∣ P^x + Q^y
     ((2*r+1).Prime → cert false (P^x) (Q^y) → cert false (Q^y) (P^x) → hit (r^(2*r)) ∧ hit ((2*r+1)^r)) ∧
     (cert true (P^x) (Q^y) → cert true (Q^y) (P^x) → ¬(2*r+1).Prime ∧ 2^r≡2 [MOD r^2])) →
    (let split := fun (X B : ℕ) => B ≡ 598 [MOD 4577] ∧ ∃ n : ℕ, ∃ b e : Fin n → ℕ,
       (∀ i, b i ≡ 899 [MOD 4577]) ∧ X = ∏ i, b i^e i
     (11 ∣ z ∨ ∃ D : ℕ, R = D^11) → ¬split (P^x) Q ∧ ¬split (Q^y) P) →
    (∀ k : ℕ, 0 < k → (8*k ∣ z ∨ ∃ D : ℕ, R = D^(8*k)) →
     ¬∃ s : ℕ, 0 < s ∧ P^x+Q^y=16^k*s^(8*k)) →
    ∃ p:ℕ, p.Prime ∧ p∣P ∧ p∣Q ∧ p∣R

def H3 : Prop := (∀ X Y Z r : ℕ, r.Prime → 3 ≤ r → X.Coprime Y → X+Y=Z^r →
     let cert := fun (strict : Bool) (T O : ℕ) => ∃ n m : ℕ, ∃ (b e : Fin n → ℕ) (q h : Fin m → ℕ)
        (g : (j : Fin m) → (ZMod (q j))ˣ) (a : Fin m → Fin n → ℕ),
        T = ∏ i, b i ^ e i ∧ (∀ j, (q j).Prime) ∧ (∀ j, r * h j = q j - 1) ∧
        (∀ j, orderOf (g j) = r) ∧
        (∀ j i, (b i : ZMod (q j)) ^ h j = (g j : ZMod (q j)) ^ a j i) ∧
        Function.Injective (Matrix.mulVec (fun j i => (a j i : ZMod r))) ∧
        (strict=true → (∀ i, (b i).Prime) ∧ ∀ j, q j ∣ O) ∧
        ∀ j, q j ∣ O ∨ ∃ u : ZMod (q j), u ^ r = (T : ZMod (q j))
     let hit := fun (d : ℕ) => d ∣ X ∨ d ∣ Y ∨ d ∣ X + Y
     ((2*r+1).Prime → cert false (X) (Y) → cert false (Y) (X) → hit (r^(2*r)) ∧ hit ((2*r+1)^r)) ∧
     (cert true (X) (Y) → cert true (Y) (X) → ¬(2*r+1).Prime ∧ 2^r≡2 [MOD r^2])) ∧
    (∀ X B Z j : ℕ, 0 < j → let split := fun (X B : ℕ) => B ≡ 598 [MOD 4577] ∧ ∃ n : ℕ, ∃ b e : Fin n → ℕ,
       (∀ i, b i ≡ 899 [MOD 4577]) ∧ X = ∏ i, b i^e i
    split X B → X + B^j ≠ Z^11) ∧
    ∀ k s D : ℕ, 0 < k → 0 < s → 16^k*s^(8*k) ≠ D^(8*k)

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R1.H1 := by
  intro obstruction remaining characters P Q R x y z pn qn rn xp yp zp eq
  have rootAt {r : ℕ} (hit : r∣z ∨ ∃ D : ℕ, R=D^r) : ∃ D : ℕ, P^x + Q^y = D^r := by
    rcases hit with ⟨k,rfl⟩ | ⟨k,rfl⟩
    · exact ⟨R^k, by rw [eq,Nat.mul_comm r k,pow_mul]⟩
    · exact ⟨k^z,eq.trans (pow_right_comm ..)⟩
  apply remaining P Q R x y z pn qn rn xp yp zp eq
  · dsimp only
    intro divides
    have power : ∃ T:ℕ, P^x+Q^y=T^11 := by
      rcases divides with ⟨u,rfl⟩|⟨u,rfl⟩
      · exact ⟨R^u,by rw [eq,Nat.mul_comm 11 u,pow_mul]⟩
      · exact ⟨u^z,eq.trans (pow_right_comm ..)⟩
    obtain ⟨T,root⟩ := power
    constructor
    · intro bad
      exact obstruction P Q x y T 11 (by have := yp.1; omega) (dvd_refl 11) bad root
    · intro bad
      exact obstruction Q P y x T 11 (by have := xp.1; omega) (dvd_refl 11) bad ((Nat.add_comm _ _).trans root)
  · intro r rp rg co hit
    obtain ⟨D, root⟩ := rootAt hit
    exact characters.1 (P^x) (Q^y) D r rp rg co root
  · dsimp only
    intro hit
    obtain ⟨D, root⟩ := rootAt hit
    constructor
    · intro bad
      exact characters.2.1 (P^x) Q D y (by have := yp.1; omega) bad root
    · intro bad
      exact characters.2.1 (Q^y) P D x (by have := xp.1; omega) bad ((Nat.add_comm _ _).trans root)
  · rintro k kp hit ⟨s,sp,shape⟩
    obtain ⟨D, root⟩ := rootAt hit
    exact characters.2.2 k s D kp sp (shape.symm.trans root)

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R3
