import OMAReductions.R_oeis_a295124_R1
import Mathlib

/-! For squarefree odd `k` with `ω` prime factors, and a prime `l > 2^(ω+1)+1`, the
residues `t` modulo `l` with `t = 0` or `2d + et = 0` or `2dt + e = 0` for some
factorisation `k = d e` number at most `1 + 2 · 2^ω < l`, so some `t` avoids all of them. -/

namespace A295124

lemma card_div {k : ℕ} (hk : k ≠ 0) (sq : Squarefree k) :
    k.divisors.card = 2 ^ k.primeFactorsList.length := by
  rw [Nat.card_divisors hk]
  have h1 : ∀ p ∈ k.primeFactors, k.factorization p + 1 = 2 := by
    intro p hp
    have := (Nat.squarefree_iff_factorization_le_one hk).mp sq p
    have hpos : 0 < k.factorization p := Nat.Prime.factorization_pos_of_dvd
      (Nat.prime_of_mem_primeFactors hp) hk (Nat.dvd_of_mem_primeFactors hp)
    omega
  rw [Finset.prod_congr rfl h1, Finset.prod_const]
  congr 1
  have hnd := (Nat.squarefree_iff_nodup_primeFactorsList hk).mp sq
  rw [← List.toFinset_card_of_nodup hnd]
  rfl

theorem main : OMA.R_oeis_a295124_R1.H1 := by
  intro k hodd sq l hl hlt
  have hk : k ≠ 0 := by rintro rfl; simp at sq
  haveI : Fact l.Prime := ⟨hl⟩
  have hl3 : 3 < l := by
    have : 2 ^ (k.primeFactorsList.length + 1) ≥ 2 := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h2 : (2 : ZMod l) ≠ 0 := by
    intro h
    have : l ∣ 2 := by exact_mod_cast (ZMod.natCast_eq_zero_iff 2 l).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this
    omega
  let f : ℕ → ZMod l := fun d => -(2 * d) / ((k / d : ℕ) : ZMod l)
  let g : ℕ → ZMod l := fun d => -((k / d : ℕ) : ZMod l) / (2 * d)
  let S : Finset (ZMod l) := insert 0 (k.divisors.image f ∪ k.divisors.image g)
  have hS : S.card < l := by
    have h1 : S.card ≤ 1 + (k.divisors.image f ∪ k.divisors.image g).card :=
      by rw [add_comm]; exact Finset.card_insert_le _ _
    have h2' := Finset.card_union_le (k.divisors.image f) (k.divisors.image g)
    have h3 := Finset.card_image_le (s := k.divisors) (f := f)
    have h4 := Finset.card_image_le (s := k.divisors) (f := g)
    rw [card_div hk sq] at h3 h4
    have : 2 ^ (k.primeFactorsList.length + 1) = 2 * 2 ^ k.primeFactorsList.length := by ring
    omega
  have hcard : S.card < Fintype.card (ZMod l) := by rwa [ZMod.card]
  obtain ⟨x, hx⟩ : ∃ x : ZMod l, x ∉ S := by
    by_contra hcon
    push_neg at hcon
    have : S = Finset.univ := Finset.eq_univ_of_forall hcon
    rw [this, Finset.card_univ] at hcard
    exact lt_irrefl _ hcard
  have hx0 : x ≠ 0 := fun h => hx (by simp [S, h])
  have hxf : ∀ d ∈ k.divisors, x ≠ f d := fun d hd h =>
    hx (by simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image]; exact Or.inr (Or.inl ⟨d, hd, h.symm⟩))
  have hxg : ∀ d ∈ k.divisors, x ≠ g d := fun d hd h =>
    hx (by simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image]; exact Or.inr (Or.inr ⟨d, hd, h.symm⟩))
  refine ⟨x.val, ?_, ?_⟩
  · intro h
    apply hx0
    rw [← ZMod.natCast_zmod_val x]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr h
  intro d e hde
  have hd0 : d ≠ 0 := by rintro rfl; simp at hde; exact hk hde
  have he0 : e ≠ 0 := by rintro rfl; simp at hde; exact hk hde
  have hdk : d ∈ k.divisors := Nat.mem_divisors.mpr ⟨⟨e, hde⟩, hk⟩
  have hek : k / d = e := by rw [hde]; exact Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd0)
  -- not both divisible
  have both : ¬ (l ∣ d ∧ l ∣ e) := by
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have : l * l ∣ k := ⟨a * b, by rw [hde, ha, hb]; ring⟩
    exact hl.one_lt.ne' (Nat.isUnit_iff.mp (sq l this))
  have xv : ((x.val : ℕ) : ZMod l) = x := ZMod.natCast_zmod_val x
  constructor
  · intro h
    have h' : (2 * (d : ZMod l) + (e : ZMod l) * x) = 0 := by
      have := (ZMod.natCast_eq_zero_iff _ _).mpr h
      push_cast at this; rwa [xv] at this
    by_cases he : (e : ZMod l) = 0
    · rw [he] at h'
      have hd' : (d : ZMod l) = 0 := by
        simp at h'; rcases h' with h' | h'
        · exact absurd h' h2
        · exact h'
      exact both ⟨(ZMod.natCast_eq_zero_iff _ _).mp hd', (ZMod.natCast_eq_zero_iff _ _).mp he⟩
    · apply hxf d hdk
      simp only [f, hek]
      field_simp
      linear_combination h'
  · intro h
    have h' : (2 * (d : ZMod l) * x + (e : ZMod l)) = 0 := by
      have := (ZMod.natCast_eq_zero_iff _ _).mpr h
      push_cast at this; rwa [xv] at this
    by_cases hd : (d : ZMod l) = 0
    · rw [hd] at h'
      have he' : (e : ZMod l) = 0 := by simpa using h'
      exact both ⟨(ZMod.natCast_eq_zero_iff _ _).mp hd, (ZMod.natCast_eq_zero_iff _ _).mp he'⟩
    · apply hxg d hdk
      simp only [g, hek]
      have : (2 * (d : ZMod l)) ≠ 0 := mul_ne_zero h2 hd
      field_simp
      linear_combination h'

end A295124

theorem OMA.solution : OMA.R_oeis_a295124_R1.H1 := A295124.main
