import OMAReductions.R_mo_104415_R1_H2_R1

/-!
# Reduction of mo-104415.R1.H2.R1.H1 to a subcubic big-integer engine and coprime-basis builder

Splits `OMA.R_mo_104415_R1_H2_R1.H1` (subcubic word-RAM coprime-basis factorization) into:
- `H1`: subcubic word-RAM big-integer multiplication and remainder engine;
- `H2`: constructing the subcubic coprime-basis factorization from that engine.
-/

namespace OMA.R_mo_104415_R1_H2_R1_H1_R1

open OMA.S_mo_104415

def H1 : Prop :=
 ∃ (L : Bool → ℕ) (C : ℕ) (c : Bool → ℕ → List Instr), (∀ b x, (c b x).length = L b) ∧
 ∀ (op : Bool) (P : List Instr) (pc M B sb a la b lb o : ℕ) (r m : ℕ → ℕ),
 let V (f : ℕ → ℕ) p l := ∑ i ∈ Finset.range l, f (p + i) * B ^ i
 let D x y u v := x + y ≤ u ∨ u + v ≤ x
 let s := if op then lb else max la lb
 let k := if s ≤ 1 then 0 else Nat.log 3 (s - 1) + 1
 let sz := (if op then 160 else 40) * 3 ^ k + 220
 let ol := if op then lb else la + lb
 (∀ i (h : i < (c op pc).length), P[pc + i]? = some ((c op pc)[i]'h)) → 32 ≤ B → B ^ 4 + 1000 < M →
 r 1 = 0 ∧ r 2 = 1 ∧ r 3 = 2 ∧ r 4 = 3 ∧ r 5 = B ∧ r 10 = sb ∧ r 47 = a ∧ r 48 = la ∧ r 49 = b ∧ r 50 = lb ∧ r 51 = o →
 (op = true → 1 ≤ lb ∧ 0 < V m b lb) → (∀ i < la, m (a + i) < B) ∧ (∀ i < lb, m (b + i) < B) →
 D sb sz a la ∧ D sb sz b lb ∧ D sb sz o ol →
 a + la + 100 < M ∧ b + lb + 100 < M ∧ o + ol + 100 < M ∧ sb + sz + 100 < M →
 ∃ t r' m', t ≤ C * (if op then la / lb + lb.log2 + 2 else 2) * 5 ^ k ∧
 (step P M)^[t] ⟨pc, r, m, false⟩ = ⟨pc + L op, r', m', false⟩ ∧ (∀ j < 52, r' j = r j) ∧
 (∀ x, (x < o ∨ o + ol ≤ x) → (x < sb ∨ sb + sz ≤ x) → m' x = m x) ∧
 (∀ i < ol, m' (o + i) < B) ∧ V m' o ol = if op then V m a la % V m b lb else V m a la * V m b lb

def H2 : Prop :=
 (∃ (L : Bool → ℕ) (C : ℕ) (c : Bool → ℕ → List Instr), (∀ b x, (c b x).length = L b) ∧
 ∀ (op : Bool) (P : List Instr) (pc M B sb a la b lb o : ℕ) (r m : ℕ → ℕ),
 let V (f : ℕ → ℕ) p l := ∑ i ∈ Finset.range l, f (p + i) * B ^ i
 let D x y u v := x + y ≤ u ∨ u + v ≤ x
 let s := if op then lb else max la lb
 let k := if s ≤ 1 then 0 else Nat.log 3 (s - 1) + 1
 let sz := (if op then 160 else 40) * 3 ^ k + 220
 let ol := if op then lb else la + lb
 (∀ i (h : i < (c op pc).length), P[pc + i]? = some ((c op pc)[i]'h)) → 32 ≤ B → B ^ 4 + 1000 < M →
 r 1 = 0 ∧ r 2 = 1 ∧ r 3 = 2 ∧ r 4 = 3 ∧ r 5 = B ∧ r 10 = sb ∧ r 47 = a ∧ r 48 = la ∧ r 49 = b ∧ r 50 = lb ∧ r 51 = o →
 (op = true → 1 ≤ lb ∧ 0 < V m b lb) → (∀ i < la, m (a + i) < B) ∧ (∀ i < lb, m (b + i) < B) →
 D sb sz a la ∧ D sb sz b lb ∧ D sb sz o ol →
 a + la + 100 < M ∧ b + lb + 100 < M ∧ o + ol + 100 < M ∧ sb + sz + 100 < M →
 ∃ t r' m', t ≤ C * (if op then la / lb + lb.log2 + 2 else 2) * 5 ^ k ∧
 (step P M)^[t] ⟨pc, r, m, false⟩ = ⟨pc + L op, r', m', false⟩ ∧ (∀ j < 52, r' j = r j) ∧
 (∀ x, (x < o ∨ o + ol ≤ x) → (x < sb ∨ sb + sz ≤ x) → m' x = m x) ∧
 (∀ i < ol, m' (o + i) < B) ∧ V m' o ol = if op then V m a la % V m b lb else V m a la * V m b lb) →
 (∀ C : ℕ, ∃ (fac : (n : ℕ) → (Fin n → Fin n → ℕ) → Fin n → Fin n → List ℕ) (q : List Instr) (d A : ℕ), C + 4 ≤ d ∧
 ∀ (n : ℕ) (w : Fin n → Fin n → ℕ), ValidInput C w → let f := fac n w
 (∀ i j, f i j = f j i) ∧ (∀ i j, w i j = 0 → f i j = []) ∧ (∀ i j, (f i j).Nodup) ∧
 (∀ i j g, g ∈ f i j → 2 ≤ g) ∧ (∀ i1 j1 i2 j2 g1 g2, g1 ∈ f i1 j1 → g2 ∈ f i2 j2 → g1 ≠ g2 → g1.Coprime g2) ∧
 (∀ i j, 0 < w i j → (f i j).prod ∣ w i j) ∧ (∀ i j p, 0 < w i j → p.Prime → p ∣ w i j → ∃ g ∈ f i j, p ∣ g) ∧
 ∃ u : ℕ, u ^ 100 ≤ A * (n + 2) ^ 299 ∧ let out := run q d n w u
 let enc := n :: (List.finRange n).flatMap (fun i => (List.finRange n).flatMap (fun j =>
 if w i j = 0 then [0] else ((f i j).length + 1) :: f i j))
 out.halted = true ∧ ∀ a : ℕ, out.mem (out.reg 0 + a) = enc.getD a 0)

theorem main : H1 → H2 → OMA.R_mo_104415_R1_H2_R1.H1 := by
  intro h1 h2
  exact h2 h1

end OMA.R_mo_104415_R1_H2_R1_H1_R1
