import OMAStatements.S_oeis_a064709

/-!
For the unique multiple of six use the adjacent multiples of five and
seven from Eggleton and MacDougall, Properties 1 to 10. H2 records that
input and their finite check. H1 sharpens the two possible orientations
to just one, and cuts the exponent pairs down to two classes modulo 12.
The remaining nine-term question in H3 stays open.
-/
namespace OMA.R_oeis_a064709_R2

def H1 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → ∀ n : ℕ, n = 2^a * 3^b → 2304 < n →
    (n-1).primeFactors.card = 2 → (n-2).primeFactors.card = 2 →
    (n+2).primeFactors.card = 2 →
    ((n % 5 = 1 ∧ n % 7 = 6) ∨ (n % 5 = 4 ∧ n % 7 = 1)) →
    n % 5 = 1 ∧ a % 12 = b % 12 ∧ (a % 12 = 1 ∨ a % 12 = 7)

def H2 : Prop :=
  ∀ m : ℕ, (∀ i : ℕ, i < 9 → (m + i).primeFactors.card = 2) →
    ∃ a b n : ℕ, 0 < a ∧ 0 < b ∧ n = 2^a * 3^b ∧ 2304 < n ∧
      ((n = m + 5 ∧ n % 5 = 1 ∧ n % 7 = 6) ∨
       (n = m + 3 ∧ n % 5 = 4 ∧ n % 7 = 1))

def H3 : Prop :=
  ∀ a b : ℕ, a % 12 = b % 12 → (a % 12 = 1 ∨ a % 12 = 7) →
    2304 < 2^a * 3^b → ∃ i : ℕ, i < 9 ∧ (2^a * 3^b - 5 + i).primeFactors.card ≠ 2

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a064709.main := by
  intro sharp locate last
  rintro ⟨m, hm⟩
  obtain ⟨a,b,n,ha,hb,hn,hN,h⟩ := locate m hm
  have good (k : ℕ) (hk : m ≤ k) (hk' : k < m + 9) : k.primeFactors.card = 2 := by
    simpa only [Nat.add_sub_of_le hk] using hm (k-m) (by omega)
  obtain ⟨h5, hab, hres⟩ := sharp a b ha hb n hn hN
    (good _ (by omega) (by omega)) (good _ (by omega) (by omega))
    (good _ (by omega) (by omega)) (by omega)
  obtain ⟨i,hi,fail⟩ := last a b hab hres (hn ▸ hN)
  exact fail (good _ (by omega) (by omega))

end OMA.R_oeis_a064709_R2
