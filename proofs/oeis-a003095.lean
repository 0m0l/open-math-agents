import OMAStatements.S_oeis_a003095

/-! Peter Bala's period conjectures, first proved here in #10759.
Builds on shortenings #58003 and #153274. David L. Harden also used the
difference of squares in his proof linked from the OEIS entry.
The argument below gives the exact first return criterion at every index
for every positive shift, simultaneously for all powers of two and five. -/

open OMA.S_oeis_a003095

namespace Orbit

private lemma increasing : StrictMono a := by
  apply strictMono_nat_of_lt_succ
  intro n
  change a n < a n ^ 2 + 1
  nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) (a n)]

private lemma residues (n : ℕ) :
    a n % 8 = (if n = 0 then 0 else if n = 1 then 1 else if n%2 = 0 then 2 else 5) ∧
    a n % 25 = (if n = 0 then 0 else if n%3 = 0 then 5 else n%3) := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨h,g⟩ := ih
    constructor
    · change (a n ^ 2 + 1) % 8 = _
      rw [Nat.add_mod, Nat.pow_mod, h]
      split_ifs <;> omega
    · change (a n ^ 2 + 1) % 25 = _
      rw [Nat.add_mod, Nat.pow_mod, g]
      have : n%3 = 0 ∨ n%3 = 1 ∨ n%3 = 2 := by omega
      rcases this with h|h|h <;> simp [h] <;> split_ifs <;> omega

private abbrev Bases (p d : ℕ) := (p = 2 ∧ d = 2) ∨ (p = 5 ∧ d = 3)

def precision (p n : ℕ) := if p = 2 then 1+n+(n-1)/2 else 1+(n+2)/3

private lemma prime {p d} (h : Bases p d) : Nat.Prime p := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

private lemma order {p x e : ℕ} (hp : Nat.Prime p)
    (lo : p^e ∣ x) (hi : ¬ p^(e+1) ∣ x) : x.factorization p = e := by
  have hx : x ≠ 0 := fun h => hi (h ▸ dvd_zero _)
  rw [hp.pow_dvd_iff_le_factorization hx] at lo hi
  omega

private lemma exactOrder {p d q : ℕ} (h : Bases p d) (hq : 0 < q) (hd : d ∣ q) (n : ℕ) :
    (a (n+q) - a n).factorization p = precision p n := by
  induction n with
  | zero =>
    simp only [Nat.zero_add, a, Nat.sub_zero]
    obtain ⟨h₂,h₅⟩ := residues q
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · change (a q).factorization 2 = 1
      apply order (by decide) <;> norm_num1 <;> split_ifs at h₂ <;> omega
    · change (a q).factorization 5 = 1
      apply order (by decide) <;> norm_num1 <;> split_ifs at h₅ <;> omega
  | succ n ih =>
    have lt := increasing (show n < n+q by omega)
    let x := a (n+q) + a n
    have step : a (n+1+q) - a (n+1) = (a (n+q) - a n)*x := by
      rw [show n+1+q = (n+q)+1 by omega]
      change (a (n+q)^2+1) - (a n^2+1) = _ * (a (n+q)+a n)
      rw [Nat.add_sub_add_right, Nat.sq_sub_sq, mul_comm]
    rw [step, Nat.factorization_mul (by omega) (show x ≠ 0 by dsimp [x]; omega),
      Finsupp.add_apply, ih]
    let e := if p=2 then (if n=0 ∨ n%2=1 then 1 else 2) else (if n%3=0 then 1 else 0)
    have val : x.factorization p = e := by
      clear step ih lt
      dsimp [x,e]
      obtain ⟨h₂,h₅⟩ := residues n
      obtain ⟨g₂,g₅⟩ := residues (n+q)
      have nz : n+q ≠ 0 := by omega
      have same : (n+q)%d = n%d := by simp [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd]
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rw [if_neg nz, same] at g₂
        clear h₅ g₅
        apply order (by decide)
        all_goals split_ifs at * <;> norm_num1 <;> omega
      · rw [if_neg nz, same] at g₅
        clear h₂ g₂
        apply order (by decide)
        all_goals
          rcases (show n%3 = 0 ∨ n%3 = 1 ∨ n%3 = 2 by omega) with r|r|r <;>
            simp [r] at h₅ g₅ ⊢ <;> split_ifs at h₅ <;> omega
    rw [val]
    dsimp [e, precision]
    split_ifs <;> omega

theorem collision {p d q k : ℕ} (h : Bases p d) (hq : 0 < q) (hk : 0 < k) (n : ℕ) :
    a (n+q) ≡ a n [MOD p^k] ↔ d ∣ q ∧ k ≤ precision p n := by
  have lt := increasing (show n<n+q by omega)
  by_cases hd : d ∣ q
  · rw [and_iff_right hd, Nat.ModEq.comm, Nat.modEq_iff_dvd' lt.le,
      (prime h).pow_dvd_iff_le_factorization (by omega), exactOrder h hq hd]
  · simp only [hd, false_and, iff_false]
    intro he
    have eq := he.of_dvd (dvd_pow_self p hk.ne')
    obtain ⟨h₂,h₅⟩ := residues n
    obtain ⟨g₂,g₅⟩ := residues (n+q)
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · change _ % 2 = _ % 2 at eq
      clear h₅ g₅
      split_ifs at * <;> omega
    · change _ % 5 = _ % 5 at eq
      clear h₂ g₂
      split_ifs at * <;> omega

/-- First index on the cycle modulo the product of positive powers of two and five. -/
def start (i j : ℕ) := max (if i ≤ 1 then 0 else (2*i+1)/3) (3*j-5)

theorem mixedCollision {i j q : ℕ} (hi : 0 < i) (hj : 0 < j) (hq : 0 < q) (n : ℕ) :
    a (n+q) ≡ a n [MOD 2^i*5^j] ↔ 6 ∣ q ∧ start i j ≤ n := by
  rw [← Nat.modEq_and_modEq_iff_modEq_mul ((by decide : Nat.Coprime 2 5).pow _ _),
    collision (Or.inl ⟨rfl,rfl⟩) hq hi, collision (Or.inr ⟨rfl,rfl⟩) hq hj]
  simp only [start, max_le_iff, precision, if_true, show ¬ (5:ℕ)=2 by decide, if_false]
  split_ifs <;> omega

private lemma twoSix (i j : ℕ) (hi : 0 < i) (hj : 0 < j) : HasEventualPeriod (2^i*5^j) 6 := by
  constructor
  · exact ⟨start i j, fun n hn => (mixedCollision hi hj (by decide) n).2 ⟨dvd_refl _,hn⟩⟩
  · rintro q hq h6 ⟨n,hn⟩
    have := ((mixedCollision hi hj hq n).1 (hn n le_rfl)).1
    omega

end Orbit

open Orbit in
theorem OMA.solution : type_of% @OMA.S_oeis_a003095.main := by
  intro k hk
  refine ⟨⟨⟨k, fun n hn => (collision (Or.inl ⟨rfl,rfl⟩) (by decide : 0 < 2) hk n).2
    ⟨dvd_refl _, by simp [precision]; omega⟩⟩, ?_⟩, ?_, ?_⟩
  · rintro q hq h2 ⟨n,hn⟩
    have := ((collision (Or.inl ⟨rfl,rfl⟩) hq hk n).1 (hn n le_rfl)).1
    omega
  · simpa [← mul_pow] using twoSix k k hk hk
  · simpa [pow_mul, ← mul_pow] using twoSix (2*k) k (by omega) hk
